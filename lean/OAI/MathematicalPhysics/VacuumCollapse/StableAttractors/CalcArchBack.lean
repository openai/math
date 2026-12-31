module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Bootstrap iteration on the real line
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

/-- Backward iteration on a half-line. E.g., to upgrade a rough bound:
you have the bound at any exponent above some threshold `c`, and a
rule to improve the exponent by `d` until target `t`. -/
public theorem arch_back (P : ℝ → Prop) {t d : ℝ} (hd : 0 < d) (c : ℝ)
    (base : ∀ b, c ≤ b → P b)
    (step : ∀ b, t ≤ b → P (b + d) → P b) : P t := by
  obtain ⟨n, hn⟩ := Archimedean.arch (c - t) hd
  have top := base _ (sub_le_iff_le_add'.mp hn)
  clear hn
  induction n with
  | zero => simpa only [zero_smul, add_zero] using top
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc] at top
    exact ih (step _ (le_add_of_nonneg_right (nsmul_nonneg hd.le n)) top)

/-- Forward induction in exact steps, from a base half-line.
`induction x using arch_ind hd a generalizing ...` -/
public theorem arch_ind {d : ℝ} (hd : 0 < d) (a : ℝ) {P : ℝ → Prop}
    (base : ∀ x, x ≤ a → P x) (step : ∀ x, P (x - d) → P x) (x : ℝ) : P x := by
  rw [← neg_neg x]
  refine arch_back (fun y => P (-y)) hd (-a)
    (fun y h => base _ (neg_le.mp h)) (fun y _ ih => step _ ?_)
  simpa only [neg_add, sub_eq_add_neg] using ih

/-- Forward iteration with steps up to d, across a closed interval. -/
public theorem arch_up (P : ℝ → Prop) {a b d : ℝ} (hab : a ≤ b) (hd : 0 < d) (base : P a)
    (step : ∀ x y, a ≤ x → x ≤ y → y ≤ b → y ≤ x + d → P x → P y) : P b := by
  suffices h : ∀ y, a ≤ y → y ≤ b → P y from h b hab le_rfl
  intro y
  induction y using arch_ind hd a with
  | base y h =>
    intro h' _
    exact h'.antisymm h ▸ base
  | step y ih =>
    intro hay hyb
    rcases le_total a (y - d) with h | h
    · have le := sub_le_self y hd.le
      exact step _ _ h le hyb (sub_le_iff_le_add.mp le_rfl) (ih h (le.trans hyb))
    · exact step _ _ le_rfl hay hyb (sub_le_iff_le_add.mp h) base

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
