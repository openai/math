module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale

/-!
# Frequency and duty

Shared by pitch construction and exterior correction in jet steering.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve

set_option autoImplicit false

/-- `K` is the frequency; `N`, inverse duty cycle, is subpower in `K`
but dominates even powers of log `K`. -/
structure Duty (K N : Scale) : Prop where
  slower : K.Bd 0 N.val
  log : N.Bd 0 (Real.log K.val)

/-- Budget K⁻² times duty price. -/
def fee (K N : Scale) (s : ℝ) : ℋ ℝ := (K.val^2)⁻¹ * N.val^s

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Carve
