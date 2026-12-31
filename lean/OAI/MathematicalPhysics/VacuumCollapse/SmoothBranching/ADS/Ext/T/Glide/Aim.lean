module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.More
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.TGlideMagnitude

/-!
# Slope test in all scenarios

Extension to `More`: the slope test for main also holds in the
iteration.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false
public section

open Stage ZoomCalc

variable [Request] [Design] [Forecast] [Block]

class Aim [Script] : Prop where
  bow [Zoom] [Desk] [Desk.Compact] [Scenario] :
    Scenario.lane = .main → Scenario.ann.toSpine.Bow Scenario.mag.h

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
