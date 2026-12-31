module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Outlook

/-!
# A global Lipschitz bound on the off switch

As with venue bounds, absolute, still needed at late iterations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge

set_option autoImplicit false

@[expose] public section

open ZoomCalc Ultra Stage Silo

variable [Request] [Design] [Forecast] [Block] [Vista] [Script]

class Switch : Prop where
  lip [Zoom] [Desk] [Desk.Compact] [Scenario] (x y) :
    |nowOff x - nowOff y| ≤ Scenario.mag.pow (-(s 477 : ℝ)) * Cart.size (x-y)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge
