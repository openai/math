module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.PlateWire

/-!
# Sky marker

An outgoing marker for axial support in the checkpoint plate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false

public section

noncomputable section

open Stage ZoomCalc

variable [Request] [Design] [Forecast] [Block] [Script] [Cast]

class Mark where
  sky [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Plate.Fn K

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
