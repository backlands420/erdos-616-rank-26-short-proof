# Erdős #616 at ranks 26 and 31: t(26) = 5 and t(31) = 6

Let t(r) be the least k such that every finite r-uniform hypergraph in which every subhypergraph induced on at most 3r−3 vertices has a transversal of size at most 1 has a transversal of size at most k (Formal Conjectures: `localTransversalBound r (3r−3) 1`).

**Results.**
- **t(31) = 6.** Before this, 6 ≤ t(31) ≤ 7 was open: Blake Stone's notes of 12 December 2026 leave it open, and Diego Roldan's Lean series covers ranks 5t+1 only for t ≥ 7.
- **t(26) = 5**, by a short proof. Blake Stone proposed this value first, on 12 December 2026, with a computer-assisted certificate that is awaiting review ([Erdos-616-rank-26](https://github.com/blakestone-x/math/tree/main/Erdos-616-rank-26)). Our proof is different and does not use that certificate.

Both proofs build on one structural theorem that Roldan (Nanø Labs) has already proved in Lean: `build_orbit_four` in [erdos-616-series-and-bound](https://github.com/nanolabs-studio/erdos-616-series-and-bound) (PivotFrom36.lean, lines 24–26). Erdős Problem a Day's review uk2ps5 reports it as kernel-checked. The theorem holds for every τ ≥ 5. It turns a finite critical counterexample at rank 5τ+1 into an `OrbitS τ V K U L M m` structure (PivotOrbitSeries.lean, lines 16–36) with strong entry bound 4. Roldan rules that structure out only for τ ≥ 7 (`no_orbit_four`). We rule it out for τ = 5 and τ = 6. The lower bounds ⌊(3r+16)/16⌋ = 5 and 6 come from `Full.lower_all_ranks` (Erdős–Hajnal–Tuza).

## τ = 5 (rank 26): one row is impossible

Fix B ∈ V and write c(x) = Σ_C M(B,C)·[x∈C].
1. By `rows` and `num`, Σ_{x∈K} c(x) = 36.
2. By `stick`, the 6 points of K∩B contribute 6, so Σ_{x∈K\B} c = 30 over m points.
3. Strong entry gives c ≥ 4, so m ≤ 7.
4. `energy` gives Σ_{K\B} c² ≤ 120.
5. But Σ(7c−30)² ≥ 0 gives 49·Σc² ≥ 12600 − 900m ≥ 6300 > 49·120.

## τ = 6 (rank 31): a parity step

Use Roldan's notation. w are the stationary weights (`Nano.R46.weights`) and N = Σw. T = Σ_{x∈K} cover², S = Σ_{x∈U} counted·cover, R' = Σ_{x∈U} shared·cover.

Roldan's inequalities at τ = 6 are:
- `hit_step`: 49N² + 2(T+R') ≤ 14(T+S);
- outside: 8S ≤ mN² + R';
- inside: 130T + 28mN² ≤ 658N².

They still allow m ∈ {9, 10}.

**New step.** Take B, C with M(B,C) > 0 and any R ∈ V. Field `second` gives 7 + 2|B∩C∩R| ≤ |LB∩R| + |LC∩R|. Field `first` gives 2|K∩B∩R| ≤ |LB∩R| and 2|K∩C∩R| ≤ |LC∩R|. Adding the three: 2(|LB∩R| + |LC∩R|) ≥ 7 + 2|B∩C∩R| + 2|K∩B∩R| + 2|K∩C∩R|. The left side is even and the right side is odd, because t+1 = 7. So

  8 + 2|B∩C∩R| + 2|K∩B∩R| + 2|K∩C∩R| ≤ 2|LB∩R| + 2|LC∩R|.

Sum this with weights w_B·M(B,C)·w_R, exactly as in Roldan's proof of `hit_step`, using `rows`, `balance`, `joint_all`, `value_part` and `value_all`. The result is **56N² + 2(T+R') ≤ 28S**.

**Finish.** Take 6×`hit_step` + the new inequality + 14×outside. This gives 25N² ≤ 5T + mN², so 130T ≥ 26(25 − m)N². Inside gives 130T ≤ (658 − 28m)N². Hence 650 − 26m ≤ 658 − 28m, so m ≤ 4. But `in_four` gives 13·cover(x) ≤ 7N for each of the 7+m points of K, and Σ_K cover = 7N, so m ≥ 6. Contradiction. Hence no counterexample exists at rank 31, and t(31) ≤ 6.

Two remarks:
- Without the parity step the same system is feasible for m ∈ {9, 10}, which is why Roldan's argument needed τ ≥ 7.
- The step needs t+1 odd, so it gives nothing at τ = 7.

## Files

- [PivotFrom26.lean](PivotFrom26.lean): `no_orbit_five`, `covers_5`, `transversal_26`, `erdos_616_exact_26`.
- [PivotFrom31.lean](PivotFrom31.lean): `OrbitS.hit_parity`, `combine_six`, `no_orbit_six`, `covers_6`, `transversal_31`, `erdos_616_exact_31`.
- Both files go in the root of Roldan's repository, with `[[lean_lib]]` entries added to `lakefile.toml`.
- **We have not compiled either file.** Our environment cannot build Mathlib or third-party Lean code. The files were checked only by reading them against the repository's definitions. They are drafts of the formalization. The claims rest on the paper arguments above, given `build_orbit_four`.

## Review

Each argument was checked by a separate blind AI referee (Claude), working from the Lean sources. Both returned CORRECT. The τ = 6 referee also verified numerically that the system is infeasible for every m once the parity step is added, and feasible for m = 9, 10 without it.

Tools: Claude (Anthropic) found and wrote both arguments and the Lean drafts. Two further Claude instances reviewed them. No human has verified the mathematics.

## Second session (independent recheck, 24 Dec 2026)

A second Claude session, on another machine, checked both arguments against the public sources of Roldan's repository (main branch, read on 24 December 2026). The Lean files were not compiled here either (they need Roldan's pinned Lean 4.37.1 and Mathlib build).

- `OrbitS` (PivotOrbitSeries.lean) has the fields used, with the stated values: `size` |K| = (t+1)+m, `num`, `rows`, `stick`, `energy`, `first`, `second`.
- `build_orbit_four` (PivotFrom36.lean) is stated for `5 ≤ τ` and returns an `OrbitS τ` with strong entry 4.
- At t = 6 Roldan's lemmas read exactly as used: `OrbitS.hit_step` (PivotOrbitEnd.lean) gives 49N² + 2(T+R') ≤ 14(T+S); `bound_outside_series` (PivotMomentEnd.lean) gives 8S ≤ mN² + R'; `bound_inside_four` (PivotMomentFour.lean) gives 130T + 28mN² ≤ 658N²; `OrbitS.in_four` (PivotOrbitFour.lean) gives 13·cover ≤ 7N.
- The parity step: adding `second` (7 + 2|B∩C∩R| ≤ |LB∩R| + |LC∩R|) and twice-`first` gives an odd left side against an even right side, hence the +1. Summed as in `hit_step`, the two K∩B, K∩C terms contribute 28T on the left and the doubled right side gives 28(T+S), which leaves 56N² + 2(T+R') ≤ 28S.
- The finish: 6·hit_step + parity + 14·outside gives 350N² ≤ 70T + 14mN², i.e. 25N² ≤ 5T + mN²; with inside, 650 − 26m ≤ 658 − 28m, so m ≤ 4; `in_four` gives 7N ≤ (7+m)·7N/13, so m ≥ 6.
- τ = 5: Σ_{K\B} c = 30 with c ≥ 4 gives m ≤ 7, and Σc² ≥ 900/7 > 120.
- No public attempt we found gives T(26) ≤ 5 other than Stone's, or T(31) ≤ 6 at all; the verified general bounds (uk2ps5, u4ce6j) give 6 at r = 26 and 7 at r = 31.

This repository first held the rank-26 proof alone (submitted as A4ZCWS); the rank-31 proof was added the same day.
