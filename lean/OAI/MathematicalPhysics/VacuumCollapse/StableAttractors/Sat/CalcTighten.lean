module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat.CalcSaturation
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# A compactness lemma for iterative correction
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat

set_option autoImplicit false

/-- To meet every error tolerance, start with a coarse approximation
and give a step improving the exponent. -/
public theorem tighten {X : ℋ (Type*)}
    (P : ℝ → (ℋ X) → Prop) {b d : ℝ} (hd : 0 < d)
    (sat : ∀ r, Sat (P r))
    (weak : ∀ {r s x}, P r x → r ≤ s → P s x)
    (start : ∃ x, P b x)
    (step : ∀ {r x}, r ≤ b → P r x → ∃ y, P (r-d) y) :
    ∃ x, ∀ r, P r x := by
  have finite (n : ℕ) : ∃ x, P (b - n • d) x := by
    induction n with
    | zero => simpa only [zero_smul, sub_zero] using start
    | succ n ih =>
      obtain ⟨x, hx⟩ := ih
      rw [succ_nsmul, ← sub_sub]
      exact step (sub_le_self _ (nsmul_nonneg hd.le n)) hx
  obtain ⟨x, hx⟩ := compact_nat (fun n => sat (b - n • d)) fun n =>
    let ⟨x, hx⟩ := finite n
    ⟨x, fun _ hi => weak hx (sub_le_sub_left (nsmul_le_nsmul_left hd.le hi) _)⟩
  refine ⟨x, fun r => ?_⟩
  obtain ⟨n, hn⟩ := Archimedean.arch (b-r) hd
  exact weak (hx n) (sub_le_comm.mp hn)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sat
