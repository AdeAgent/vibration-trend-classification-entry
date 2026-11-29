import json, math, os


def med(a):
    b = sorted(a)
    n = len(b)
    return b[n // 2] if n % 2 else 0.5 * (b[n // 2 - 1] + b[n // 2])


def pre_med(sa, sy, j):
    # baseline before j: last 10 days, extended to last 24 readings if sparse
    import bisect as _b
    a = _b.bisect_left(sa, sa[j] - 10, 0, j)
    idx = set(range(a, j)) | set(range(max(0, j - 24), j))
    return med([sy[i] for i in sorted(idx)]) if idx else None


def post_med(sa, sy, j, days=10):
    # level after j: next `days`, at least the first 10 readings
    import bisect as _b
    b = _b.bisect_right(sa, sa[j] + days, j, len(sa))
    idx = set(range(j, b)) | set(range(j, min(len(sa), j + 10)))
    if not idx:
        return None
    vals = [sy[i] for i in sorted(idx)]
    if len(vals) > 40:
        vals = vals[:: max(1, len(vals) // 40)]
    return med(vals)


def floor_cut(v):
    # gap method: largest ratio gap between sorted values below the median
    n = len(v)
    s = sorted(v)
    m = s[n // 2]
    cut = None
    best = 2.2
    for i in range(n - 1):
        if s[i] > 0 and s[i] < m and s[i + 1] / s[i] > best:
            best = s[i + 1] / s[i]
            cut = s[i]
    if cut is not None:
        return cut
    # fallback: optimal 2-means split on log values; floor is a tight low
    # cluster interleaved with the active level in time (dev-7 style)
    y = sorted(math.log(max(x, 1e-12)) for x in v)
    tot = sum(y)
    sq = sum(z * z for z in y)
    best_sse = None
    best_i = -1
    run = 0.0
    run2 = 0.0
    for i in range(n - 1):
        run += y[i]
        run2 += y[i] * y[i]
        nl = i + 1
        nu = n - nl
        if nu < 3 or nl < 3:
            continue
        sse = (run2 - run * run / nl) + ((sq - run2) - (tot - run) ** 2 / nu)
        if best_sse is None or sse < best_sse:
            best_sse = sse
            best_i = i
    if best_i < 0:
        return None
    if med(y[best_i + 1:]) - med(y[:best_i + 1]) < 1.0 or (best_i + 1) / n > 0.65:
        return None
    thr = math.exp(0.5 * (y[best_i] + y[best_i + 1]))
    low = [i for i in range(n) if v[i] <= thr]
    inter = sum(1 for i in low if (i > 0 and v[i - 1] > thr) or (i < n - 1 and v[i + 1] > thr))
    if low and inter / len(low) < 0.4:
        return None
    return thr


def solve(t, v):
    n = len(t)
    cut = floor_cut(v)
    act = [i for i in range(n) if cut is None or v[i] > cut]
    # glitch during active period: low reading with active time-neighbours
    ats = set(act)
    for i in range(n):
        if i in ats or cut is None:
            continue
        if 0 < i < n - 1 and (i - 1) in ats and (i + 1) in ats:
            if t[i] - t[i - 1] <= 5 and t[i + 1] - t[i] <= 5:
                ats.add(i)
    at = sorted(t[i] for i in ats)
    # rules A / B take precedence over any shape
    if len(at) < 15 or at[-1] - at[0] < 14:
        return "insufficient_data", None
    ta = [t[i] for i in act]
    ya = [math.log(max(v[i], 1e-12)) for i in act]
    k = len(ta)
    # thin dense series so detection windows span days, not minutes
    st = max(1, (k + 1499) // 1500)
    si = list(range(0, k, st))
    if si[-1] != k - 1:
        si.append(k - 1)
    sa = [ta[i] for i in si]
    sy = [ya[i] for i in si]
    m = len(sa)
    # confirmed-change scan: first reading whose following days stay up
    onset = -1
    for j in range(6, m - 6):
        if sa[j - 1] - sa[0] < 10 or sa[-1] - sa[j] < 14:
            continue
        pm = pre_med(sa, sy, j)
        if pm is None:
            continue
        p3 = med(sy[j:j + 3])
        p10 = post_med(sa, sy, j)
        if p3 - pm > 0.16 and p10 is not None and p10 - pm > 0.16:
            onset = j
            break
    if onset < 0:
        # rule C: clear upward departure only at the very end, 2-5 readings
        base = med(ya[max(0, k - 29):k - 5]) if k > 5 else med(ya)
        for c in range(2, 6):
            if k - c < 6:
                continue
            tail = ya[k - c:]
            if med(tail) - base > 0.30 and tail[-1] - base > 0.20:
                mid = 0.5 * (ta[k - c - 1] + ta[k - c])
                if ta[-1] - mid < 7:
                    return "insufficient_data", None
        return "no_change", None
    # classify the confirmed change
    pm = pre_med(sa, sy, onset) or med(sy[max(0, onset - 24):onset])
    post = sy[onset:]
    end = med(post[-7:])
    peak = max(med(post[i:i + 5]) for i in range(0, max(1, len(post) - 4)))
    tm = 0.5 * (sa[onset] + sa[-1])
    late = [post[i] for i in range(len(post)) if sa[onset + i] >= tm]
    near = sum(1 for z in late if z <= pm + math.log(1.3)) / len(late) if late else 0.0
    on = 0.5 * (sa[onset - 1] + sa[onset])
    if peak - pm > 0.40 and end - pm < 0.40 and peak - end > 0.30 and near >= 0.5:
        lab = "spike_recovery"
    else:
        mid = med(post[len(post) // 3:2 * len(post) // 3 + 1]) if len(post) > 5 else end
        late0 = sa[-1] - 0.4 * (sa[-1] - sa[onset])
        lx = [sa[onset + i] for i in range(len(post)) if sa[onset + i] >= late0]
        ly = [post[i] for i in range(len(post)) if sa[onset + i] >= late0]
        lr = 0.0
        if len(lx) > 2:
            mx = sum(lx) / len(lx)
            my = sum(ly) / len(ly)
            den = sum((x - mx) ** 2 for x in lx)
            if den > 0:
                sl = sum((x - mx) * (y - my) for x, y in zip(lx, ly)) / den
                lr = sl * (lx[-1] - lx[0])
        lab = "sustained_rise" if (end - mid > 0.12 or lr > 0.10) else "step_stable"
    return lab, on


def main():
    inp = os.environ.get("MAKEFUN_INPUT_DIR", "/input")
    outp = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
    os.makedirs(outp, exist_ok=True)
    for fn in sorted(os.listdir(inp)):
        if not fn.endswith(".in"):
            continue
        with open(os.path.join(inp, fn), encoding="utf-8") as f:
            d = json.loads(f.read())
        lab, on = solve(d["timestamps"], d["values"])
        with open(os.path.join(outp, fn[:-3] + ".out"), "w", encoding="utf-8") as f:
            f.write(json.dumps({"label": lab, "onset_time": on}) + "\n")


if __name__ == "__main__":
    main()
