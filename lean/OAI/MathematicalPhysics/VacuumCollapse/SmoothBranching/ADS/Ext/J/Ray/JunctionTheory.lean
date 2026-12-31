module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Junction
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysValid

/-!
# Normal form for Junction rays
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

/-- Two small-cost paths delivering a junction island.
See `Junction.Normalizes` for the hypotheses on the station and incoming graph. -/
class JunctionTheory [Rule] : Prop where
  normalize [Zoom] [Request] [Design] [Forecast] (j : Junction) :
    j.book.Valid j.toStage → j.Normalizes

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray
