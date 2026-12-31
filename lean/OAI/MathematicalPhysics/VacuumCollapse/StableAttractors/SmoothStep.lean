module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Rescaled smooth step
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SmoothStep

set_option autoImplicit false

/-- Smooth step from zero to one on the interval from `a` to `b` (`a < b`). -/
def step (a b x : ℝ) : ℝ :=
  Real.smoothTransition ((x-a)/(b-a))

theorem step_contDiff (a b : ℝ) {n : ℕ∞} : ContDiff ℝ n (step a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem step_nonneg (a b x : ℝ) : 0 ≤ step a b x := Real.smoothTransition.nonneg _

theorem step_le (a b x : ℝ) : step a b x ≤ 1 := Real.smoothTransition.le_one _

theorem step_mem (a b x : ℝ) : step a b x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨step_nonneg a b x, step_le a b x⟩

variable {a b x : ℝ}

theorem step_zero (h : a < b) (hx : x ≤ a) : step a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr h.le))

theorem step_one (h : a < b) (hx : b ≤ x) : step a b x = 1 :=
  Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr h)).mpr (sub_le_sub hx le_rfl))

theorem step_mono (hab : a < b) : Monotone (step a b) :=
  fun _ _ h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub h le_rfl) (sub_nonneg.mpr hab.le))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SmoothStep
