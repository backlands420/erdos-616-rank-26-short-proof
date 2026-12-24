# Erdős #616 at rank 26: a short proof that t(26) = 5

**Claim (partial result on Erdős #616).** Let t(r) be the least k such that every finite r-uniform hypergraph in which every subhypergraph induced on at most 3r−3 vertices has a transversal of size at most 1 has a transversal of size at most k. Then **t(26) = 5**.

**Priority.** t(26) = 5 was first proposed by Blake Stone on 12 December 2026 as a computer-assisted proof awaiting review ([Erdos-616-rank-26](https://github.com/blakestone-x/math/tree/main/Erdos-616-rank-26)). What is new here is a different, short proof: it reduces the upper bound to one structural theorem that Diego Roldan (Nanø Labs) already proved in Lean, and adds a ten-line counting step. It does not use Stone's certificate.

## The proof

**Lower bound.** t(26) ≥ ⌊(3·26+16)/16⌋ = 5 by the Erdős–Hajnal–Tuza construction. It is formalized as `Full.lower_all_ranks` in Roldan's repository [erdos-616-series-and-bound](https://github.com/nanolabs-studio/erdos-616-series-and-bound) (PivotFullNumbered.lean).

**Upper bound.** In the same repository, `build_orbit_four` (PivotFrom36.lean, lines 24–26) is proved for every τ ≥ 5. Starting from a finite critical counterexample at rank 5τ+1, it produces an `OrbitS τ V K U L M m` structure (PivotOrbitSeries.lean, lines 16–36) together with the strong entry bound

  x ∈ K, B ∈ V, x ∉ B  ⟹  c_B(x) := Σ_{C∈V} M(B,C)·[x ∈ C] ≥ 4.

Roldan uses it for τ ≥ 7 through a weighted walk argument (`no_orbit_four`). For τ = 5 a single row is already impossible. Fix B ∈ V (field `live`).

1. Fields `rows` (Σ_C M(B,C) = 6) and `num` (|K∩C| = 6 for every C) give Σ_{x∈K} c_B(x) = 6·6 = 36.
2. Field `stick` gives c_B(x) = 1 for the 6 points of K∩B, so Σ_{x∈K\B} c_B(x) = 30, and |K\B| = m by `size` and `num`.
3. Strong entry gives c_B(x) ≥ 4 on K\B, so 4m ≤ 30 and **m ≤ 7**.
4. Field `energy` gives Σ_{x∈K\B} c_B(x)² ≤ 6·5·5 − 6·5 = **120**.
5. But Σ_{x∈K\B} (7c_B(x) − 30)² ≥ 0 gives 49·Σc² ≥ 420·30 − 900m ≥ 12600 − 6300 = 6300, so Σc² ≥ 900/7 > 128 > 120. Contradiction.

So no counterexample exists at rank 26, and t(26) ≤ 5. (Over the reals the row bounds are tight at m = 7.5, so the argument really uses that m is an integer. The same count does not exclude τ = 6 or τ = 7, which matches the fact that Roldan needed the walk argument for τ ≥ 7.)

## Files

- [PivotFrom26.lean](PivotFrom26.lean): the counting step as `no_orbit_five`, then `covers_5`, `transversal_26` (any collection of 26-sets, also infinite) and `erdos_616_exact_26 : localTransversalBound 26 75 1 = 5` in the Formal Conjectures form. It goes in the root of Roldan's repository, with `[[lean_lib]] name = "PivotFrom26"` added to `lakefile.toml`.
- **We have not compiled this file**: our cloud environment cannot build Mathlib. It was checked by reading against the repository's definitions only. The mathematical argument above is complete on paper, given Roldan's `build_orbit_four`, which Erdős Problem a Day's review uk2ps5 reports as kernel-checked (leanchecker on PivotUpper36, which imports PivotFrom36).

## Review

An independent AI referee (Claude, blind, working from the Lean sources only) checked each step against the definitions of `OrbitS`, `mass`, `pin`, `value_count`, `finite_start`, `SeriesRule`, `Start`, `Critical`, `lower_all_ranks` and Formal Conjectures' `localTransversalBound`. Verdict: correct, with small fixes to the Lean draft, which have been applied.

Tools: Claude (Anthropic) found and wrote the argument and the Lean draft. A second Claude instance reviewed it. No human has verified the mathematics.

## Second session (independent recheck, 24 Dec 2026)

A second Claude session, on another machine, checked the argument against the public sources of Roldan's repository (main branch, read on 24 December 2026):

- `OrbitS` in PivotOrbitSeries.lean has exactly the fields used above, with these values at t = 5: `size` |K| = 6 + m, `num` |K∩B| = 6, `rows` Σ_C M(B,C) = 6, `stick` c_B(x) = 1 on K∩B, and `energy` Σ_{x∈K\B} c_B(x)² + 30 ≤ 150.
- `build_orbit_four` in PivotFrom36.lean is stated for `5 ≤ τ` and returns an `OrbitS τ` together with the bound c_B(x) ≥ 4 off B, as used.
- The arithmetic: Σ_{K\B} c_B = 36 − 6 = 30 with c_B ≥ 4 gives m ≤ 7; Σ(7c − 30)² ≥ 0 gives 49·Σc² ≥ 420·30 − 900m ≥ 6300, so Σc² ≥ 128.6 > 120. In the Lean file's final `omega` step this is 12600 ≤ 49·120 + 900·7 = 12180, which is false, as required.
- Neither Roldan's verified general bounds (uk2ps5, u4ce6j) nor any other public attempt we found gives T(26) ≤ 5: at r = 26 they give 6.

Not done: the Lean file was not compiled here either (it needs Roldan's pinned Lean 4.37.1 and Mathlib build).
