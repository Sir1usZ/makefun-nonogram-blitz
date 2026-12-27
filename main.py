import posix

REV8 = [0] * 256
for _i in range(1, 256):
    REV8[_i] = (REV8[_i >> 1] >> 1) | ((_i & 1) << 7)


def make_meta(L, clues):
    K = len(clues)
    lo = [0] * K
    hi = [0] * K
    p = 0
    for k in range(K):
        lo[k] = p
        p += clues[k] + 1
    p = L
    for k in range(K - 1, -1, -1):
        p -= clues[k]
        hi[k] = p
        p -= 1
    rmask = [((1 << (hi[k] - lo[k] + 1)) - 1) << lo[k] for k in range(K)]
    return (L, (1 << L) - 1, K, clues, sum(clues), rmask, tuple(set(clues)), 25 - L)


def check_exact(bits, clues, K):
    x = bits
    for k in range(K):
        if not x:
            return False
        y = x >> ((x & -x).bit_length() - 1)
        rl = (~y & -~y).bit_length() - 1
        if rl != clues[k]:
            return False
        x = y >> rl
    return x == 0


def solve_line_dp(meta, c1, c0):
    L, full, K, clues, tot, rmask, uniq_w, rsh = meta
    if c1 & c0:
        return None
    if K == 0:
        return None if c1 else (0, full)

    n1 = c1.bit_count()
    if n1 > tot:
        return None
    if n1 == tot:
        return (c1, full ^ c1) if check_exact(c1, clues, K) else None
    p1 = full ^ c0
    np1 = p1.bit_count()
    if np1 < tot:
        return None
    if np1 == tot:
        return (p1, c0) if check_exact(p1, clues, K) else None

    r8 = REV8
    free = full ^ c1
    c1_l1 = c1 << 1
    vc = {}
    for w in uniq_w:
        r = c0
        rem = w - 1
        sh = 1
        while rem:
            step = sh if rem >= sh else rem
            r |= r >> step
            rem -= step
            sh <<= 1
        vc[w] = ((1 << (L - w + 1)) - 1) & ~r & ~c1_l1 & ~(c1 >> w)

    fwd = [0] * K
    f = vc[clues[0]] & rmask[0] & ((((c1 & -c1) << 1) - 1) if c1 else full)
    if not f:
        return None
    fwd[0] = f
    for k in range(1, K):
        S = (f << (clues[k - 1] + 1)) & full
        if not S:
            return None
        f = ((((free + (S & free)) ^ free) | S) & full) & vc[clues[k]] & rmask[k]
        if not f:
            return None
        fwd[k] = f

    def rev(x):
        return ((r8[x & 255] << 17) | (r8[(x >> 8) & 255] << 9) | (r8[(x >> 16) & 255] << 1) | (x >> 24)) >> rsh

    c1_r = rev(c1)
    free_r = full ^ c1_r
    vrc = {w: rev(vc[w]) >> (w - 1) for w in uniq_w}

    bwd_r = [0] * K
    wl = clues[K - 1]
    b = vrc[wl] & ((((c1_r & -c1_r) << 1) - 1) if c1_r else full)
    if not b:
        return None
    bwd_r[K - 1] = b
    for k in range(K - 2, -1, -1):
        S = (b << (clues[k + 1] + 1)) & full
        if not S:
            return None
        b = ((((free_r + (S & free_r)) ^ free_r) | S) & full) & vrc[clues[k]]
        if not b:
            return None
        bwd_r[k] = b

    valid = [0] * K
    can1 = 0
    for k in range(K):
        w = clues[k]
        vk = fwd[k] & (rev(bwd_r[k]) >> (w - 1))
        if not vk:
            return None
        valid[k] = vk
        r = vk
        rem = w - 1
        sh = 1
        while rem:
            step = sh if rem >= sh else rem
            r |= r << step
            rem -= step
            sh <<= 1
        can1 |= r

    can0 = (1 << (valid[0].bit_length() - 1)) - 1
    vl = valid[K - 1]
    me = (vl & -vl).bit_length() - 1 + wl
    if me < L:
        can0 |= full ^ ((1 << me) - 1)

    for k in range(1, K):
        E = (valid[k - 1] << clues[k - 1]) & free
        rh = (((free + E) ^ free) | E) & free
        Br = rev((valid[k] >> 1) & free)
        rl = rev((((free_r + Br) ^ free_r) | Br) & free_r)
        can0 |= rh & rl

    nc1 = full ^ can0
    nc0 = full ^ can1
    return None if (nc1 & nc0) else (nc1, nc0)


def build_dom(L, clues, c1, c0, limit=8192, swar_lim=256):
    K = len(clues)
    if K == 0:
        return (0,) if c1 else None
    min_rem = [0] * (K + 1)
    for k in range(K - 1, -1, -1):
        min_rem[k] = clues[k] + (1 + min_rem[k + 1] if k + 1 < K else 0)

    cnt = [[0] * (L + 2) for _ in range(K + 1)]
    for p in range(c1.bit_length(), L + 2):
        cnt[K][p] = 1

    put_ok = [0] * K
    for k in range(K - 1, -1, -1):
        w = clues[k]
        blk = (1 << w) - 1
        row, nxt = cnt[k], cnt[k + 1]
        pok = 0
        for p in range(L - min_rem[k], -1, -1):
            tot = 0 if ((c1 >> p) & 1) else row[p + 1]
            pw = p + w
            if not ((blk << p) & c0) and (pw == L or not ((c1 >> pw) & 1)):
                cp = nxt[pw + 1]
                if cp:
                    tot += cp
                    pok |= 1 << p
            row[p] = tot
        put_ok[k] = pok

    M = cnt[0][0]
    if M == 0:
        return (0,)
    if M > limit:
        return None

    unk = ((1 << L) - 1) ^ (c1 | c0)
    unk_cols = []
    m = unk
    while m:
        bt = m & -m
        m ^= bt
        unk_cols.append(bt.bit_length() - 1)
    U = len(unk_cols)
    if U == 0:
        return None

    reach = [0] * (K + 1)
    reach[0] = 1
    for k in range(K):
        w1, rk, pok, row = clues[k] + 1, reach[k], put_ok[k], cnt[k]
        nr = 0
        for p in range(L - min_rem[k] + 1):
            bit = 1 << p
            if rk & bit:
                if not ((c1 >> p) & 1) and row[p + 1]:
                    rk |= bit << 1
                if pok & bit:
                    nr |= 1 << (p + w1)
        reach[k] = rk
        reach[k + 1] |= nr

    first_u = [U] * (L + 2)
    ui = 0
    for p in range(L + 2):
        while ui < U and unk_cols[ui] < p:
            ui += 1
        first_u[p] = ui

    nxt_h = [[0] * U] * (L + 2)
    for k in range(K - 1, -1, -1):
        w = clues[k]
        w1, pok, rk, row, nxt_c = w + 1, put_ok[k], reach[k], cnt[k], cnt[k + 1]
        cur_h = [None] * (L + 2)
        last_blk = k == K - 1
        for p in range(L - min_rem[k], -1, -1):
            bit = 1 << p
            if not (rk & bit):
                continue
            c_skip = 0 if ((c1 >> p) & 1) else row[p + 1]
            c_put = nxt_c[p + w1] if (pok & bit) else 0
            pw = p + w
            if c_skip and c_put:
                hs = cur_h[p + 1]
                ones_put = ((1 << c_put) - 1) << c_skip
                out = hs[:]
                idx = first_u[p]
                if last_blk:
                    while idx < U and unk_cols[idx] < pw:
                        out[idx] |= ones_put
                        idx += 1
                else:
                    hp = nxt_h[p + w1]
                    while idx < U:
                        if unk_cols[idx] < pw:
                            out[idx] |= ones_put
                        elif hp[idx]:
                            out[idx] |= hp[idx] << c_skip
                        idx += 1
                cur_h[p] = out
            elif c_skip:
                cur_h[p] = cur_h[p + 1]
            else:
                out = nxt_h[p + w1][:]
                ones_put = (1 << c_put) - 1
                idx = first_u[p]
                while idx < U and unk_cols[idx] < pw:
                    out[idx] = ones_put
                    idx += 1
                cur_h[p] = out
        nxt_h = cur_h

    u_h1 = nxt_h[0]
    all_m = (1 << M) - 1
    h1 = [all_m if ((c1 >> i) & 1) else 0 for i in range(L)]
    h0 = [all_m if ((c0 >> i) & 1) else 0 for i in range(L)]
    for idx, pos in enumerate(unk_cols):
        x = u_h1[idx]
        h1[pos] = x
        h0[pos] = all_m ^ x

    if M <= swar_lim:
        S = M + 1
        one = gmask = lmax = H0 = H1 = 0
        g2bt = {}
        for idx, pos in enumerate(unk_cols):
            sh = idx * S
            one |= 1 << sh
            gb = 1 << (sh + M)
            gmask |= gb
            lmax |= all_m << sh
            H0 |= h0[pos] << sh
            H1 |= h1[pos] << sh
            g2bt[gb] = 1 << pos
        return (1, M, h1, h0, one, gmask, lmax, H0, H1, g2bt)
    return (2, M, h1, h0, tuple((1 << pos, h0[pos], h1[pos]) for pos in unk_cols))


def solve_nonogram(R, C, rc, cc):
    metas = ([make_meta(C, cl) for cl in rc], [make_meta(R, cl) for cl in cc])
    fulls = ((1 << C) - 1, (1 << R) - 1)
    g1 = ([0] * R, [0] * C)
    g0 = ([0] * R, [0] * C)

    q = [(1 << R) - 1, (1 << C) - 1]
    while q[0] or q[1]:
        for s in (0, 1):
            os = 1 - s
            s1, s0, o1, o0, sm = g1[s], g0[s], g1[os], g0[os], metas[s]
            while q[s]:
                lb = q[s] & -q[s]
                q[s] ^= lb
                i = lb.bit_length() - 1
                res = solve_line_dp(sm[i], s1[i], s0[i])
                if res is None:
                    return None
                n1, n0 = res
                d1, d0 = n1 ^ s1[i], n0 ^ s0[i]
                if d1 or d0:
                    s1[i], s0[i] = n1, n0
                    for dm, tgt, opp in ((d1, o1, o0), (d0, o0, o1)):
                        while dm:
                            bt = dm & -dm
                            dm ^= bt
                            j = bt.bit_length() - 1
                            if opp[j] & lb:
                                return None
                            tgt[j] |= lb
                            q[os] |= bt

    r1, c1 = g1
    r0, c0 = g0
    r_full, c_full = fulls
    if all((r1[r] | r0[r]) == r_full for r in range(R)):
        return r1

    doms = ([None] * R, [None] * C)
    alives = ([0] * R, [0] * C)
    fast = [0, 0]
    for s, n_lines, L_len, clues_s in ((0, R, C, rc), (1, C, R, cc)):
        s1, s0, sf, sd, sa = g1[s], g0[s], fulls[s], doms[s], alives[s]
        fm = 0
        for i in range(n_lines):
            if (s1[i] | s0[i]) != sf:
                d = build_dom(L_len, clues_s[i], s1[i], s0[i])
                if d is not None:
                    if d[0] == 0:
                        return None
                    sd[i] = d
                    sa[i] = (1 << d[1]) - 1
                    fm |= 1 << i
        fast[s] = fm

    alc = ([{} for _ in range(R)], [{} for _ in range(C)])
    dpc = ([{} for _ in range(R)], [{} for _ in range(C)])
    r_dom, c_dom = doms
    r_alive, c_alive = alives

    def propagate(rq, cq):
        qs = [rq, cq]
        f0, f1 = fast
        while qs[0] or qs[1]:
            fqs = [qs[0] & f0, qs[1] & f1]
            if fqs[0] or fqs[1]:
                qs[0] ^= fqs[0]
                qs[1] ^= fqs[1]
                while fqs[0] or fqs[1]:
                    for s in (0, 1):
                        if not fqs[s]:
                            continue
                        os = 1 - s
                        s1, s0, sf = g1[s], g0[s], fulls[s]
                        o1, o0 = g1[os], g0[os]
                        sd, sa, salc = doms[s], alives[s], alc[s]
                        od, oa = doms[os], alives[os]
                        while fqs[s]:
                            lb = fqs[s] & -fqs[s]
                            fqs[s] ^= lb
                            i = lb.bit_length() - 1
                            a1, a0 = s1[i], s0[i]
                            if (a1 | a0) == sf:
                                continue
                            al = sa[i]
                            cache = salc[i]
                            res = cache.get(al)
                            if res is None:
                                d = sd[i]
                                n1, n0 = a1, a0
                                if d[0] == 1:
                                    _, _, _, _, one, gmask, lmax, H0, H1, g2bt = d
                                    rep = al * one
                                    gm = (((rep & H0) + lmax) & gmask) ^ gmask
                                    while gm:
                                        b = gm & -gm
                                        gm ^= b
                                        n1 |= g2bt[b]
                                    gm = (((rep & H1) + lmax) & gmask) ^ gmask
                                    while gm:
                                        b = gm & -gm
                                        gm ^= b
                                        n0 |= g2bt[b]
                                else:
                                    unk = sf ^ (a1 | a0)
                                    if not (al & (al - 1)):
                                        for bt, _, hc1 in d[4]:
                                            if unk & bt:
                                                if al & hc1:
                                                    n1 |= bt
                                                else:
                                                    n0 |= bt
                                    else:
                                        for bt, hc0, hc1 in d[4]:
                                            if unk & bt:
                                                if not (al & hc0):
                                                    n1 |= bt
                                                elif not (al & hc1):
                                                    n0 |= bt
                                res = (n1, n0)
                                cache[al] = res
                            else:
                                n1, n0 = res
                            d1 = n1 & ~a1
                            d0 = n0 & ~a0
                            if d1 or d0:
                                s1[i] = a1 | d1
                                s0[i] = a0 | d0
                                for dm, tgt, opp, didx in ((d1, o1, o0, 2), (d0, o0, o1, 3)):
                                    while dm:
                                        bt = dm & -dm
                                        dm ^= bt
                                        j = bt.bit_length() - 1
                                        if opp[j] & lb:
                                            return False
                                        tgt[j] |= lb
                                        dj = od[j]
                                        if dj is not None:
                                            oal = oa[j] & dj[didx][i]
                                            if not oal:
                                                return False
                                            oa[j] = oal
                                            fqs[os] |= bt
                                        else:
                                            qs[os] |= bt
                continue

            s = 0 if qs[0] else 1
            os = 1 - s
            lb = qs[s] & -qs[s]
            qs[s] ^= lb
            i = lb.bit_length() - 1
            s1, s0 = g1[s], g0[s]
            a1, a0 = s1[i], s0[i]
            cache = dpc[s][i]
            key = (a1, a0)
            res = cache.get(key)
            if res is None:
                res = solve_line_dp(metas[s][i], a1, a0)
                if res is None:
                    return False
                cache[key] = res
            n1, n0 = res
            d1, d0 = n1 ^ a1, n0 ^ a0
            if d1 or d0:
                s1[i], s0[i] = n1, n0
                o1, o0, od, oa = g1[os], g0[os], doms[os], alives[os]
                for dm, tgt, opp, didx in ((d1, o1, o0, 2), (d0, o0, o1, 3)):
                    while dm:
                        bt = dm & -dm
                        dm ^= bt
                        j = bt.bit_length() - 1
                        if opp[j] & lb:
                            return False
                        tgt[j] |= lb
                        dj = od[j]
                        if dj is not None:
                            oal = oa[j] & dj[didx][i]
                            if not oal:
                                return False
                            oa[j] = oal
                        qs[os] |= bt
        return True

    def dfs():
        br = -1
        bc = -1
        best_u = 100
        for r in range(R):
            unk = r_full ^ (r1[r] | r0[r])
            if unk:
                u = unk.bit_count()
                if u < best_u:
                    best_u = u
                    br = r
                    bc = (unk & -unk).bit_length() - 1
                    if u == 1:
                        break
        if best_u > 1:
            for c in range(C):
                unk = c_full ^ (c1[c] | c0[c])
                if unk:
                    u = unk.bit_count()
                    if u < best_u:
                        best_u = u
                        bc = c
                        br = (unk & -unk).bit_length() - 1
                        if u == 1:
                            break
        if br == -1:
            return True

        snap = (r1[:], r0[:], c1[:], c0[:], r_alive[:], c_alive[:])
        rbit, cbit = 1 << br, 1 << bc
        rd, cd = r_dom[br], c_dom[bc]
        for tgt_r, tgt_c, opp_r, opp_c, didx in ((r1, c1, r0, c0, 2), (r0, c0, r1, c1, 3)):
            if not ((opp_r[br] & cbit) or (opp_c[bc] & rbit)):
                tgt_r[br] |= cbit
                tgt_c[bc] |= rbit
                ok = True
                if rd is not None:
                    al = r_alive[br] & rd[didx][bc]
                    if not al:
                        ok = False
                    else:
                        r_alive[br] = al
                if ok and cd is not None:
                    al = c_alive[bc] & cd[didx][br]
                    if not al:
                        ok = False
                    else:
                        c_alive[bc] = al
                if ok and propagate(rbit, cbit) and dfs():
                    return True
            r1[:], r0[:], c1[:], c0[:], r_alive[:], c_alive[:] = snap
        return False

    return r1 if dfs() else None


def main():
    env = posix.environ
    in_d = env.get(b"MAKEFUN_INPUT_DIR", b"/input")
    out_d = env.get(b"MAKEFUN_OUTPUT_DIR", b"/output")
    fn = next(f for f in posix.listdir(in_d) if f.endswith(b".in"))
    fd = posix.open(in_d + b"/" + fn, 0)
    raw = posix.read(fd, 65536)
    posix.close(fd)

    lines = raw.splitlines()
    p0 = lines[0].split()
    R, C = int(p0[0]), int(p0[1])
    rc = [() if ln == b"0" else tuple(int(x) for x in ln.split() if x != b"0") for ln in lines[1 : 1 + R]]
    cc = [() if ln == b"0" else tuple(int(x) for x in ln.split() if x != b"0") for ln in lines[1 + R : 1 + R + C]]

    sol = solve_nonogram(R, C, rc, cc)
    out = bytearray()
    for r in range(R):
        row = sol[r]
        for c in range(C):
            out.append(35 if (row >> c) & 1 else 46)
        out.append(10)

    out_p = out_d + b"/" + fn[:-3] + b".out"
    try:
        fd = posix.open(out_p, 577, 420)
    except FileNotFoundError:
        posix.mkdir(out_d)
        fd = posix.open(out_p, 577, 420)
    posix.write(fd, out)
    posix.close(fd)


main()
