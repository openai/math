module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastRootRun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRate

/-!
# Leak score

Following ADS Y, tracking leakage in the weak norm (to control even
the far tail of a classical run). We use one continuous score.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak

set_option autoImplicit false

public section

open Years Ultra

class Meter [Request] [Design] [Scene] [Pace] where
  score [Horizon] [UIdx] : RunField → ℝ

export Meter (score)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Leak
