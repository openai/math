module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.SimultaneousIndex

/-!
# Operations on prime indices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Ix

/-- Induction on legal indices. -/
theorem induction {motive : Ix → Prop} {i : Ix} (hi : 0 ≤ i)
    (zero : motive 0)
    (single : ∀ p t, 0 ≤ t → motive (Finsupp.single p t))
    (sup : ∀ i j, 0 ≤ i → 0 ≤ j → motive i → motive j → motive (i ⊔ j)) :
    motive i := by
  induction i using Finsupp.induction with
  | zero => exact zero
  | single_add p t i hp _ ih =>
    have hp' : i p = 0 := by simpa using hp
    have ht : 0 ≤ t := by simpa [hp'] using hi p
    have hi' : 0 ≤ i := by
      intro q
      by_cases he : p = q
      · subst q
        simp [hp']
      · simpa [he] using hi q
    have eq : Finsupp.single p t + i = Finsupp.single p t ⊔ i := by
      ext q
      by_cases he : p = q
      · subst q
        simp [hp', ht]
      · simp [he, show 0 ≤ i q from hi' q]
    rw [eq]
    exact sup _ _ (Finsupp.single_nonneg.mpr ht) hi' (single p t ht) (ih hi')

variable {i j k : Ix}

theorem sup_degree_add_inf (i j : Ix) :
    (i ⊔ j).degree + (i ⊓ j).degree = i.degree + j.degree := by
  rw [← map_add, ← map_add]
  congr 1
  ext p
  simp only [Finsupp.add_apply, Finsupp.sup_apply, Finsupp.inf_apply]
  rcases le_total (i p) (j p) with h|h
  · rw [sup_eq_right.mpr h, inf_eq_left.mpr h, add_comm]
  · rw [sup_eq_left.mpr h, inf_eq_right.mpr h]

theorem sup_add_left (i j k : Ix) : (i + j) ⊔ (i + k) = i + (j ⊔ k) := by
  ext p
  simp only [Finsupp.add_apply, Finsupp.sup_apply]
  rcases le_total (j p) (k p) with h|h
  · rw [sup_eq_right.mpr h, sup_eq_right.mpr (add_le_add_right h _)]
  · rw [sup_eq_left.mpr h, sup_eq_left.mpr (add_le_add_right h _)]

theorem sup_single (hi : 0 ≤ i) (p : Nat.Primes) (t : ℝ) :
    i ⊔ Finsupp.single p t = i + Finsupp.single p (max (t - i p) 0) := by
  ext q
  by_cases he : p = q
  · subst q
    rw [Finsupp.add_apply, Finsupp.sup_apply, Finsupp.single_eq_same, Finsupp.single_eq_same]
    rw [add_max, add_zero, add_sub_cancel, max_comm]
  · simp [he, show 0 ≤ i q from hi q]

end Ix

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
