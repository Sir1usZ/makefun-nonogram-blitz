import posix


def solve_nonogram(r_cnt, c_cnt, row_clues, col_clues):
    all_c = (1 << c_cnt) - 1
    all_r = (1 << r_cnt) - 1

    def prep(clues, length):
        k = len(clues)
        if k == 0:
            return (0, (), (), (), (), (), 0)
        min_s = [0] * k
        pos = 0
        for i in range(k):
            min_s[i] = pos
            pos += clues[i] + 1
        max_s = [0] * k
        pos = length
        for i in range(k - 1, -1, -1):
            pos -= clues[i]
            max_s[i] = pos
            pos -= 1
        bmasks = tuple((1 << cl) - 1 for cl in clues)
        pls = []
        for i in range(k):
            cl = clues[i]
            bm = bmasks[i]
            arr = []
            for p in range(min_s[i], max_s[i] + 1):
                sep = 0
                if p > 0:
                    sep |= 1 << (p - 1)
                end = p + cl
                if end < length:
                    sep |= 1 << end
                arr.append((1 << p, bm << p, sep))
            pls.append(tuple(arr))
        slack = max_s[0] - min_s[0]
        return (k, clues, tuple(min_s), tuple(max_s), bmasks, tuple(pls), slack)

    r_meta = [prep(cl, c_cnt) for cl in row_clues]
    c_meta = [prep(cl, r_cnt) for cl in col_clues]
    r_sums = [sum(cl) for cl in row_clues]
    c_sums = [sum(cl) for cl in col_clues]
    cache = {}

    def solve_line(meta, length, all_mask, m1, m0, cache_key, target_sum):
        key = (cache_key, m1, m0)
        if key in cache:
            return cache[key]

        k, clues, min_s, max_s, bmasks, pls, _ = meta
        if k == 0:
            out = None if m1 else (0, all_mask)
            cache[key] = out
            return out

        # O(1) cardinality shortcuts before running 4-pass DP
        c1_cnt = m1.bit_count()
        if c1_cnt > target_sum:
            cache[key] = None
            return None
        poss1 = all_mask ^ m0
        p1_cnt = poss1.bit_count()
        if p1_cnt < target_sum:
            cache[key] = None
            return None
        if c1_cnt == target_sum:
            m0 = all_mask ^ m1
        elif p1_cnt == target_sum:
            m1 = poss1

        # Fast-path verification when line is fully determined
        if (m1 | m0) == all_mask:
            x = m1
            idx = 0
            while x:
                lsb = x & -x
                p = lsb.bit_length() - 1
                shifted = x >> p
                run_len = (~shifted & (shifted + 1)).bit_length() - 1
                if idx >= k or clues[idx] != run_len:
                    cache[key] = None
                    return None
                idx += 1
                x ^= ((1 << run_len) - 1) << p
            out = (m1, m0) if idx == k else None
            cache[key] = out
            return out

        fit = [0] * k
        for i in range(k):
            f = 0
            for bit, bm_p, sep_p in pls[i]:
                if not ((bm_p & m0) or (sep_p & m1)):
                    f |= bit
            if not f:
                cache[key] = None
                return None
            fit[i] = f

        fwd = [0] * k
        if m1:
            first1 = (m1 & -m1).bit_length() - 1
            f0 = fit[0] & ((1 << (first1 + 1)) - 1)
        else:
            f0 = fit[0]
        if not f0:
            cache[key] = None
            return None
        fwd[0] = f0

        for i in range(1, k):
            prev_f = fwd[i - 1]
            prev_cl = clues[i - 1]
            fi = fit[i]
            can = False
            nf = 0
            for p in range(min_s[i], max_s[i] + 1):
                sep = p - 1
                if (m1 >> sep) & 1:
                    can = False
                else:
                    q = sep - prev_cl
                    if q >= 0 and ((prev_f >> q) & 1):
                        can = True
                if can and ((fi >> p) & 1):
                    nf |= 1 << p
            if not nf:
                cache[key] = None
                return None
            fwd[i] = nf

        valid = [0] * k
        last1 = m1.bit_length() - 1 if m1 else -1
        min_last_p = last1 - clues[k - 1] + 1
        vk = fwd[k - 1] & ~((1 << min_last_p) - 1) if min_last_p > 0 else fwd[k - 1]
        if not vk:
            cache[key] = None
            return None
        valid[k - 1] = vk

        for i in range(k - 2, -1, -1):
            next_v = valid[i + 1]
            cl = clues[i]
            fi = fwd[i]
            next_xs = max_s[i + 1]
            can = False
            nv = 0
            for p in range(max_s[i], min_s[i] - 1, -1):
                sep = p + cl
                if (m1 >> sep) & 1:
                    can = False
                else:
                    q = sep + 1
                    if q <= next_xs and ((next_v >> q) & 1):
                        can = True
                if can and ((fi >> p) & 1):
                    nv |= 1 << p
            if not nv:
                cache[key] = None
                return None
            valid[i] = nv

        can1 = 0
        for i in range(k):
            bm = bmasks[i]
            m = valid[i]
            while m:
                lsb = m & -m
                can1 |= bm * lsb
                m ^= lsb

        can0 = 0
        hi0 = valid[0].bit_length() - 1
        if hi0 > 0:
            can0 |= (1 << hi0) - 1
        lo_last = (valid[k - 1] & -valid[k - 1]).bit_length() - 1
        after_last = lo_last + clues[k - 1]
        if after_last < length:
            can0 |= all_mask ^ ((1 << after_last) - 1)

        for i in range(k - 1):
            vi = valid[i]
            vn = valid[i + 1]
            cl = clues[i]
            lo_x = min_s[i] + cl
            hi_x = max_s[i + 1] - 1
            if lo_x > hi_x:
                continue
            lmask = 0
            reach = False
            for x in range(lo_x, hi_x + 1):
                if (m1 >> x) & 1:
                    reach = False
                else:
                    if (vi >> (x - cl)) & 1:
                        reach = True
                    if reach:
                        lmask |= 1 << x
            if not lmask:
                continue
            rmask = 0
            reach = False
            for x in range(hi_x, lo_x - 1, -1):
                if (m1 >> x) & 1:
                    reach = False
                else:
                    if (vn >> (x + 1)) & 1:
                        reach = True
                    if reach:
                        rmask |= 1 << x
            can0 |= lmask & rmask

        nm1 = all_mask ^ can0
        nm0 = all_mask ^ can1
        if nm1 & nm0:
            cache[key] = None
            return None
        out = (nm1, nm0)
        cache[key] = out
        return out

    def propagate(r1, r0, c1, c0, dr, dc):
        gained = 0
        while dr or dc:
            while dr:
                lsb = dr & -dr
                r = lsb.bit_length() - 1
                dr ^= lsb
                om1 = r1[r]
                om0 = r0[r]
                res = solve_line(r_meta[r], c_cnt, all_c, om1, om0, r, r_sums[r])
                if res is None:
                    return -1
                nm1, nm0 = res
                d1 = nm1 ^ om1
                d0 = nm0 ^ om0
                if d1 or d0:
                    r1[r] = nm1
                    r0[r] = nm0
                    rbit = 1 << r
                    m = d1
                    while m:
                        cl = m & -m
                        c = cl.bit_length() - 1
                        m ^= cl
                        if c0[c] & rbit:
                            return -1
                        c1[c] |= rbit
                        dc |= cl
                        gained += 1
                    m = d0
                    while m:
                        cl = m & -m
                        c = cl.bit_length() - 1
                        m ^= cl
                        if c1[c] & rbit:
                            return -1
                        c0[c] |= rbit
                        dc |= cl
                        gained += 1
            while dc:
                lsb = dc & -dc
                c = lsb.bit_length() - 1
                dc ^= lsb
                om1 = c1[c]
                om0 = c0[c]
                res = solve_line(c_meta[c], r_cnt, all_r, om1, om0, r_cnt + c, c_sums[c])
                if res is None:
                    return -1
                nm1, nm0 = res
                d1 = nm1 ^ om1
                d0 = nm0 ^ om0
                if d1 or d0:
                    c1[c] = nm1
                    c0[c] = nm0
                    cbit = 1 << c
                    m = d1
                    while m:
                        rl = m & -m
                        r = rl.bit_length() - 1
                        m ^= rl
                        if r0[r] & cbit:
                            return -1
                        r1[r] |= cbit
                        dr |= rl
                        gained += 1
                    m = d0
                    while m:
                        rl = m & -m
                        r = rl.bit_length() - 1
                        m ^= rl
                        if r1[r] & cbit:
                            return -1
                        r0[r] |= cbit
                        dr |= rl
                        gained += 1
        return gained

    def count_unknowns(r1, r0):
        tot = 0
        for r in range(r_cnt):
            tot += (all_c ^ (r1[r] | r0[r])).bit_count()
        return tot

    def pick_candidates(r1, r0, c1, c0, limit=8):
        r_unk = [all_c ^ (r1[r] | r0[r]) for r in range(r_cnt)]
        c_unk = [all_r ^ (c1[c] | c0[c]) for c in range(c_cnt)]
        r_uc = [u.bit_count() for u in r_unk]
        c_uc = [u.bit_count() for u in c_unk]
        # Focus on the tightest rows first for fast candidate scoring
        active_rows = sorted((r_uc[r], r) for r in range(r_cnt) if r_uc[r])[:8]
        cands = []
        for ru, r in active_rows:
            u = r_unk[r]
            kn = r1[r] | r0[r]
            m = u
            while m:
                cl = m & -m
                c = cl.bit_length() - 1
                m ^= cl
                cu = c_uc[c]
                adj = 0
                if c > 0 and ((kn >> (c - 1)) & 1):
                    adj += 2
                if c + 1 < c_cnt and ((kn >> (c + 1)) & 1):
                    adj += 2
                ckn = c1[c] | c0[c]
                if r > 0 and ((ckn >> (r - 1)) & 1):
                    adj += 2
                if r + 1 < r_cnt and ((ckn >> (r + 1)) & 1):
                    adj += 2
                score = adj * 32 - (ru + cu) * 4 - min(ru, cu) * 8
                cands.append((score, r, c))
        cands.sort(reverse=True)
        return [(r, c) for _, r, c in cands[:limit]]

    def dfs(r1, r0, c1, c0):
        while True:
            rem = count_unknowns(r1, r0)
            if rem == 0:
                return r1

            cands = pick_candidates(r1, r0, c1, c0, 12)
            deduced = False
            best_score = -1
            best_branch = None

            for idx_c, (r, c) in enumerate(cands):
                if idx_c >= 4 and best_score >= 48:
                    break
                cbit = 1 << c
                rbit = 1 << r
                # Probe 1
                a_r1, a_r0, a_c1, a_c0 = r1[:], r0[:], c1[:], c0[:]
                a_r1[r] |= cbit
                a_c1[c] |= rbit
                g1 = propagate(a_r1, a_r0, a_c1, a_c0, rbit, cbit)
                if g1 < 0:
                    # Forced 0!
                    r0[r] |= cbit
                    c0[c] |= rbit
                    if propagate(r1, r0, c1, c0, rbit, cbit) < 0:
                        return None
                    deduced = True
                    break
                if g1 + 1 == rem:
                    return a_r1

                # Probe 0
                b_r1, b_r0, b_c1, b_c0 = r1[:], r0[:], c1[:], c0[:]
                b_r0[r] |= cbit
                b_c0[c] |= rbit
                g0 = propagate(b_r1, b_r0, b_c1, b_c0, rbit, cbit)
                if g0 < 0:
                    # Forced 1!
                    r1[:] = a_r1
                    r0[:] = a_r0
                    c1[:] = a_c1
                    c0[:] = a_c0
                    deduced = True
                    break
                if g0 + 1 == rem:
                    return b_r1

                # Shared-intersection deduction across both probes
                dr = 0
                dc = 0
                for ri in range(r_cnt):
                    sh1 = (a_r1[ri] & b_r1[ri]) ^ r1[ri]
                    sh0 = (a_r0[ri] & b_r0[ri]) ^ r0[ri]
                    if sh1 or sh0:
                        r1[ri] |= sh1
                        r0[ri] |= sh0
                        dr |= 1 << ri
                        dc |= sh1 | sh0
                        rbi = 1 << ri
                        m = sh1
                        while m:
                            cl = m & -m
                            c1[cl.bit_length() - 1] |= rbi
                            m ^= cl
                        m = sh0
                        while m:
                            cl = m & -m
                            c0[cl.bit_length() - 1] |= rbi
                            m ^= cl
                if dr:
                    if propagate(r1, r0, c1, c0, dr, dc) < 0:
                        return None
                    deduced = True
                    break

                # Max-impact branch heuristic (Wu-Lin-Chen)
                sc = min(g1, g0) * 16 + g1 + g0
                if sc > best_score:
                    best_score = sc
                    if g1 >= g0:
                        best_branch = ((a_r1, a_r0, a_c1, a_c0), (b_r1, b_r0, b_c1, b_c0))
                    else:
                        best_branch = ((b_r1, b_r0, b_c1, b_c0), (a_r1, a_r0, a_c1, a_c0))
                if g1 >= 10 and g0 >= 10:
                    break

            if deduced:
                continue

            first, second = best_branch
            sol = dfs(first[0], first[1], first[2], first[3])
            if sol is not None:
                return sol
            return dfs(second[0], second[1], second[2], second[3])

    row1 = [0] * r_cnt
    row0 = [0] * r_cnt
    col1 = [0] * c_cnt
    col0 = [0] * c_cnt
    if propagate(row1, row0, col1, col0, all_r, all_c) < 0:
        raise ValueError("Unsolvable puzzle")
    sol = dfs(row1, row0, col1, col0)
    if sol is None:
        raise ValueError("No solution found")
    out = bytearray()
    for r in range(r_cnt):
        m = sol[r]
        for c in range(c_cnt):
            out.append(35 if (m >> c) & 1 else 46)
        out.append(10)
    return bytes(out)


def main():
    env = posix.environ
    in_dir = env.get(b"MAKEFUN_INPUT_DIR", b"/input")
    out_dir = env.get(b"MAKEFUN_OUTPUT_DIR", b"/output")
    fname = next(f for f in posix.listdir(in_dir) if f.endswith(b".in"))
    fd = posix.open(in_dir + b"/" + fname, 0)
    raw = posix.read(fd, 65536)
    posix.close(fd)
    lines = raw.splitlines()
    parts = lines[0].split()
    r_cnt = int(parts[0])
    c_cnt = int(parts[1])

    def parse_clue(s):
        vals = [int(x) for x in s.split()]
        return () if (len(vals) == 1 and vals[0] == 0) else tuple(vals)

    row_clues = [parse_clue(lines[1 + i]) for i in range(r_cnt)]
    col_clues = [parse_clue(lines[1 + r_cnt + j]) for j in range(c_cnt)]
    ans = solve_nonogram(r_cnt, c_cnt, row_clues, col_clues)
    out_p = out_dir + b"/" + fname[:-3] + b".out"
    try:
        fd = posix.open(out_p, 577, 420)
    except FileNotFoundError:
        posix.mkdir(out_dir)
        fd = posix.open(out_p, 577, 420)
    posix.write(fd, ans)
    posix.close(fd)


main()
