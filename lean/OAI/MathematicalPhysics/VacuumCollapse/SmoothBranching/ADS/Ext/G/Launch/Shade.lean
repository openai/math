module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Sure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Pulse.CanvasPigment

/-!
# Views of the dial family

Reflecting proof (ADS chapter G). We use the perturbed cones, spliced
to the fixed cut from `Lens`. The integration and response in the pump
uses various angular width tiers; `plan` gives the respective plans and
`Q` is the actual pivot matrix as the dial moves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Pr

variable [Request] [Design] [Block] [Loom]

class Shade where
  plan : ℝ → Echo.Plan
  front : Dial → WGeo.Glass
  Q : Dial → KMat 3 3

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
