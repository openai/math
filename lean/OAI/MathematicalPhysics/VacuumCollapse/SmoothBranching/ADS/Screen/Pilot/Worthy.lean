module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pilot.ExteriorEllPilotGood
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Block

/-!
# Pilot scale condition

An admissibility condition on the stationary pilot in the
small-body/screen construction (ADS). Besides
`Pilot.Good`, we need a lower bound on angular momentum
and a bound on the regularity price (width cost).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pilot

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block]

/-- Scale and regularity window for a pilot. -/
structure Worthy (p : Pilot) : Prop extends Pilot.Good p where
  width_lo : (c 130 : ℝ) ≤ p.width
  width_hi : p.width ≤ (c 130 : ℝ) * s 400
  spin_ne : p.spin ≠ 0
  spin_cost : Price (-2 * (s 400 : ℝ)) p.spin⁻¹

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pilot
