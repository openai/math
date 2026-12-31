module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastSkyFormed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Config

/-!
# The stage-wise reference estimates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky

set_option autoImplicit false

@[expose] public section

open Ultra ScaleClock

class SkyAPI [Request] [ScaleClock] : Prop where
  reference : Ev (R.Good Request.k ∧ Formed R.ref)

class CoreScaleAPI [Request] [Design] [Scene] [ScaleClock] : Prop where
  timing : Ev (R.m = m ∧ 20 ≤ R.T)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky
