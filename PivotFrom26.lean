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
# Erdős 616: the rank-26 case

`build_orbit_four` (in `PivotFrom36`, by Diego Roldan / Nanø Labs) turns a critical
counterexample with `5 ≤ τ` into an `OrbitS τ` structure with the strong entry bound `4`.
For `τ = 5` a single row of that structure is already impossible:
the counts `c x` of the `m` points of `K \ B` add up to `(τ+1)τ = 30`, each is at least `4`
(so `m ≤ 7`), and their squares add up to at most `(τ+1)τ(τ-1) = 120`; but
`(7c-30)^2 ≥ 0` summed over `K \ B` gives `49·Σc² ≥ 420·30 - 900·m ≥ 6300 > 49·120`.
-/

namespace Nano.Pivots
open Finset

variable {α : Type} [DecidableEq α]
    {V : Finset (Finset α)} {K U : Finset α}
    {L : Finset α → Finset α} {M : Finset α → Finset α → ℕ} {m : ℕ}

public theorem no_orbit_five (a : OrbitS 5 V K U L M m)
    (strong_entry : ∀ z ∈ K, ∀ B ∈ V, z ∉ B → 4 ≤ mass V (M B) (pin z)) : False := by
  obtain ⟨B, b⟩ := a.live
  -- the counts of one row
  let c : α → ℕ := fun x => mass V (M B) (pin x)
  let d : α → ℕ := fun x => if x ∈ B then 0 else c x
  let e : α → ℕ := fun x => if x ∈ B then 0 else 1
  let g : α → ℕ := fun x => if x ∈ B then 1 else 0
  -- (1) the row total is 6·6
  have total : ∑ x ∈ K, c x = (5+1) * (5+1) := by
    have h1 : ∑ x ∈ K, c x = mass V (M B) (fun R => (K ∩ R).card) :=
      value_count V (M B) K
    have h2 : mass V (M B) (fun R => (K ∩ R).card) = mass V (M B) (fun _ => 5 + 1) :=
      mass_congr (fun R r => a.num R r)
    rw [h1, h2, mass_const, a.rows B b]
  -- (2) the points of B ∩ K
  have hg : ∑ x ∈ K, g x = (K ∩ B).card := by
    simp only [g, card_eq_sum_ones, ← sum_ite_mem]
  have hnum := a.num B b
  have hK := a.size
  -- (3) pointwise facts on K
  have p1 : ∀ x ∈ K, c x + e x = d x + 1 := by
    intro x hx
    by_cases h : x ∈ B
    · have s := a.stick x hx B b h
      simp only [c, d, e, h, if_true]
      omega
    · simp only [d, e, h, if_false]
  have p2 : ∀ x ∈ K, e x + g x = 1 := by
    intro x _
    by_cases h : x ∈ B <;> simp [e, g, h]
  have p3 : ∀ x ∈ K, 4 * e x ≤ d x := by
    intro x hx
    by_cases h : x ∈ B
    · simp [d, e, h]
    · simp only [d, e, h, if_false, mul_one]
      exact strong_entry x hx B b h
  have p4 : ∀ x ∈ K, 420 * d x ≤ 49 * (d x * d x) + 900 * e x := by
    intro x _
    by_cases h : x ∈ B
    · simp [d, e, h]
    · simp only [d, e, h, if_false, mul_one]
      nlinarith [sq_nonneg ((7 : ℤ) * (c x : ℤ) - 30)]
  have p5 : ∀ x ∈ K, (if x ∈ B then 0
      else mass V (M B) (pin x) * mass V (M B) (pin x)) = d x * d x := by
    intro x _
    by_cases h : x ∈ B <;> simp [d, h]
  -- (4) summed facts
  have s1 : ∑ x ∈ K, c x + ∑ x ∈ K, e x = ∑ x ∈ K, d x + K.card := by
    rw [← sum_add_distrib, card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl p1
  have s2 : ∑ x ∈ K, e x + ∑ x ∈ K, g x = K.card := by
    rw [← sum_add_distrib, card_eq_sum_ones]
    exact sum_congr rfl p2
  have s3 : 4 * ∑ x ∈ K, e x ≤ ∑ x ∈ K, d x := by
    rw [mul_sum]
    exact sum_le_sum p3
  have s4 : 420 * ∑ x ∈ K, d x ≤ 49 * ∑ x ∈ K, d x * d x + 900 * ∑ x ∈ K, e x := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum p4
  have s5 : ∑ x ∈ K, d x * d x + (5+1)*5 ≤ (5+1)*5*5 := by
    have en := a.energy B b
    rw [sum_congr rfl p5] at en
    exact en
  -- (5) arithmetic: Σe = m (s2, hg, hnum, hK), Σd = 30 (s1, total), m ≤ 7 (s3),
  --     and then s4, s5 give 12600 ≤ 49·120 + 900·7 = 12180, false
  omega

public theorem Start.impossible_5 {F : Finset (Finset α)}
    (s : Start 5 F) (crit : Critical 5 F) : False := by
  obtain ⟨_,_,_,_,_,_,a,b⟩ := build_orbit_four s crit (by omega)
  exact no_orbit_five a b

public theorem covers_5 {H : Set (Finset α)} (rule : SeriesRule 5 H) : Covers H 5 := by
  by_contra fail
  obtain ⟨_,_,s,crit⟩ := finite_start (by omega) rule fail
  exact s.impossible_5 crit

/- Arbitrary collections of 26-sets, including infinite collections. -/
public theorem transversal_26 (H : Set (Finset α))
    (uniform : ∀ A ∈ H, A.card = 26)
    (local_rule : ∀ U : Finset α, U.card ≤ 3*26-3 → ∀ A ∈ H, A ⊆ U →
        ∃ z ∈ A, ∀ B ∈ H, B ⊆ U → z ∈ B) :
    ∃ T : Finset α, T.card ≤ 5 ∧ ∀ A ∈ H, ∃ z ∈ T, z ∈ A := by
  have rule : SeriesRule 5 H := ⟨uniform, fun U h => local_rule U (by omega)⟩
  obtain ⟨T,sz,meet⟩ := covers_5 rule
  refine ⟨T,sz,?_⟩
  intro A ha
  obtain ⟨z,hz⟩ := meet A ha
  exact ⟨z,(mem_inter.mp hz).2,(mem_inter.mp hz).1⟩

public theorem numbered_26 (n : ℕ)
    (H : Finset (Finset (Fin n))) (h : FC.Finset.IsUniform H 26)
    (p : ∀ S : Finset (Fin n), S.card ≤ 3*26-3 →
      FC.Set.HasFiniteTransversal (FC.Finset.hypergraphInduce H S : Set (Finset (Fin n))) 1) :
    FC.Set.HasFiniteTransversal (H : Set (Finset (Fin n))) 5 := by
  refine transversal_26 (↑H : Set (Finset (Fin n))) h ?_
  intro S s A a sub
  obtain ⟨D,c,g⟩ := p S s
  obtain ⟨z,d,q⟩ := g A (mem_filter.mpr ⟨a,sub⟩)
  refine ⟨z,q,?_⟩
  intro B b u
  obtain ⟨w,e,j⟩ := g B (mem_filter.mpr ⟨b,u⟩)
  have eq := card_le_one.mp c w e z d
  exact eq ▸ j

/-- Erdős 616 at rank 26: `t(26) = 5`. -/
public theorem erdos_616_exact_26 :
    FC.Hypergraph.localTransversalBound 26 (3*26-3) 1 = ((5 : ℕ) : ℕ∞) := by
  apply le_antisymm (iInf₂_le 5 (numbered_26))
  have old := Full.lower_all_ranks 26 (by omega)
  rwa [show (3*26+16)/16 = 5 by omega] at old

#print axioms no_orbit_five
#print axioms covers_5
#print axioms transversal_26
#print axioms erdos_616_exact_26

end Nano.Pivots
