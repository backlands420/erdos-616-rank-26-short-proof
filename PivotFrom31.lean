module

public import PivotFrom36
import all PivotFrom36
public import PivotStatement
import all PivotStatement
public import PivotFullNumbered
import all PivotFullNumbered
public import PivotMassSeries
import all PivotMassSeries
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős 616: the rank-31 case (draft, NOT compiled by the authors)

`build_orbit_four` (PivotFrom36, Diego Roldan / Nanø Labs) holds for `5 ≤ τ`.
Roldan's closing inequalities (`no_orbit_four`) only work for `τ ≥ 7`; at `τ = 6` they leave
`m ∈ {9, 10}`. We add one parity step. Because `t + 1 = 7` is odd, the fields `second`
and `first` give, for `M B C > 0` and every `R`,

  `8 + 2|B∩C∩R| + 2|K∩B∩R| + 2|K∩C∩R| ≤ 2|L B∩R| + 2|L C∩R|`

(one more than the sum of the three inequalities, since the right side is even and the
constant `7` is odd). Summed with the stationary weights this is `hit_parity`:
`56 N² + 2(T + R') ≤ 28 S`. Together with Roldan's `hit_step`, `bound_outside_series`
and `bound_inside_four` it forces `m ≤ 4`, while `in_four` forces `m ≥ 6`.
-/

namespace Nano.Pivots
open Finset

variable {α : Type} [DecidableEq α]
    {V : Finset (Finset α)} {K U : Finset α}
    {L : Finset α → Finset α} {M : Finset α → Finset α → ℕ}
    {w : Finset α → ℕ} {m : ℕ}

public theorem OrbitS.hit_parity (a : OrbitS 6 V K U L M m) (bal : balance 6 V w M) :
    56 * ((∑ B ∈ V, w B)*(∑ B ∈ V, w B)) +
      2 * ((∑ x ∈ K, cover V w x * cover V w x) +
           (∑ x ∈ U, shared V w M x * cover V w x)) ≤
      28 * (∑ x ∈ U, counted V w L x * cover V w x) := by
  let N := ∑ B ∈ V, w B
  have z : step V w M (fun B C => N * 8 + 2 * value (cover V w) (B ∩ C) +
        2 * value (cover V w) (K ∩ B) + 2 * value (cover V w) (K ∩ C)) ≤
      step V w M (fun B C => 2 * value (cover V w) (L B) + 2 * value (cover V w) (L C)) := by
    refine step_le fun B b C c h => ?_
    have key : mass V w (fun R => 8 + 2 * (B ∩ C ∩ R).card + 2 * (K ∩ B ∩ R).card +
          2 * (K ∩ C ∩ R).card) ≤
        mass V w (fun R => 2 * (L B ∩ R).card + 2 * (L C ∩ R).card) := by
      refine mass_le fun R r => ?_
      have s2 := a.second B b C c h R r
      have f1 := a.first B b R r
      have f2 := a.first C c R r
      omega
    simp only [mass_add, mass_scale, mass_const] at key
    rw [value_count, value_count, value_count, value_count, value_count]
    change (∑ B ∈ V, w B) * 8 + _ ≤ _
    linarith [key]
  have unif : step V w M (fun _ _ => N * 8) = 7 * 8 * (N*N) := by
    rw [step_first a.rows (fun _ => N * 8), mass_const]
    dsimp [N]
    ring
  rw [step_add, step_add, step_add, unif, step_scale (c:=2), step_scale (c:=2),
      step_scale (c:=2), step_add, step_scale (c:=2), step_scale (c:=2),
      a.joint_all, step_first a.rows (fun B => value (cover V w) (K ∩ B)),
      step_last bal (fun C => value (cover V w) (K ∩ C)),
      step_first a.rows (fun B => value (cover V w) (L B)),
      step_last bal (fun C => value (cover V w) (L C)),
      value_part, a.value_all] at z
  linarith [z]

public theorem combine_six {T S R Z : ℕ} (pos : 0 < Z) (big : 6 ≤ m)
    (inside : 130*T + 28*m*Z ≤ 658*Z)
    (next : 49*Z + 2*(T+R) ≤ 14*(T+S))
    (parity : 56*Z + 2*(T+R) ≤ 28*S)
    (outside : 8*S ≤ m*Z + R) : False := by
  have six := Nat.mul_le_mul_right Z big
  linarith only [pos, inside, next, parity, outside, six]

public theorem no_orbit_six (a : OrbitS 6 V K U L M m)
    (strong_entry : ∀ z ∈ K, ∀ B ∈ V, z ∉ B → 4 ≤ mass V (M B) (pin z)) : False := by
  obtain ⟨w,pos,bal⟩ := Nano.R46.weights V a.live (6+1) M a.rows
  have bounds := fun x (hx : x ∈ K) => a.in_four strong_entry bal hx
  -- m ≥ 6 from the upper bound on each cover and Σ_K cover = 7N
  have big : 6 ≤ m := by
    have s := sum_le_sum (fun x hx => (bounds x hx).2)
    rw [← mul_sum, sum_const, smul_eq_mul, a.size, a.part_fixed w] at s
    by_contra hm
    have hm' : m ≤ 5 := by omega
    have := Nat.mul_le_mul_right ((6+1) * ∑ B ∈ V, w B) hm'
    nlinarith [pos, s, this]
  have inside := bound_inside_four a.size (a.part_fixed w)
    (fun _ hx => (bounds _ hx).1) (fun _ hx => (bounds _ hx).2)
  have outside := bound_outside_series (t := 6) (a.part_low w) (fun x _ => a.count_low w x)
    (fun _ hx => a.out_entry bal hx)
  have next := a.hit_step bal
  have parity := a.hit_parity bal
  have hit := a.hit_sum w
  apply combine_six (Nat.mul_pos pos pos) big
  · simpa using inside
  · nlinarith [next]
  · nlinarith [parity]
  · nlinarith [outside, hit]

public theorem Start.impossible_6 {F : Finset (Finset α)}
    (s : Start 6 F) (crit : Critical 6 F) : False := by
  obtain ⟨_,_,_,_,_,_,a,b⟩ := build_orbit_four s crit (by omega)
  exact no_orbit_six a b

public theorem covers_6 {H : Set (Finset α)} (rule : SeriesRule 6 H) : Covers H 6 := by
  by_contra fail
  obtain ⟨_,_,s,crit⟩ := finite_start (by omega) rule fail
  exact s.impossible_6 crit

public theorem transversal_31 (H : Set (Finset α))
    (uniform : ∀ A ∈ H, A.card = 31)
    (local_rule : ∀ U : Finset α, U.card ≤ 3*31-3 → ∀ A ∈ H, A ⊆ U →
        ∃ z ∈ A, ∀ B ∈ H, B ⊆ U → z ∈ B) :
    ∃ T : Finset α, T.card ≤ 6 ∧ ∀ A ∈ H, ∃ z ∈ T, z ∈ A := by
  have rule : SeriesRule 6 H := ⟨uniform, fun U h => local_rule U (by omega)⟩
  obtain ⟨T,sz,meet⟩ := covers_6 rule
  refine ⟨T,sz,?_⟩
  intro A ha
  obtain ⟨z,hz⟩ := meet A ha
  exact ⟨z,(mem_inter.mp hz).2,(mem_inter.mp hz).1⟩

public theorem numbered_31 (n : ℕ)
    (H : Finset (Finset (Fin n))) (h : FC.Finset.IsUniform H 31)
    (p : ∀ S : Finset (Fin n), S.card ≤ 3*31-3 →
      FC.Set.HasFiniteTransversal (FC.Finset.hypergraphInduce H S : Set (Finset (Fin n))) 1) :
    FC.Set.HasFiniteTransversal (H : Set (Finset (Fin n))) 6 := by
  refine transversal_31 (↑H : Set (Finset (Fin n))) h ?_
  intro S s A a sub
  obtain ⟨D,c,g⟩ := p S s
  obtain ⟨z,d,q⟩ := g A (mem_filter.mpr ⟨a,sub⟩)
  refine ⟨z,q,?_⟩
  intro B b u
  obtain ⟨w,e,j⟩ := g B (mem_filter.mpr ⟨b,u⟩)
  have eq := card_le_one.mp c w e z d
  exact eq ▸ j

/-- Erdős 616 at rank 31: `t(31) = 6`. -/
public theorem erdos_616_exact_31 :
    FC.Hypergraph.localTransversalBound 31 (3*31-3) 1 = ((6 : ℕ) : ℕ∞) := by
  apply le_antisymm (iInf₂_le 6 (numbered_31))
  have old := Full.lower_all_ranks 31 (by omega)
  rwa [show (3*31+16)/16 = 6 by omega] at old

#print axioms OrbitS.hit_parity
#print axioms no_orbit_six
#print axioms covers_6
#print axioms erdos_616_exact_31

end Nano.Pivots
