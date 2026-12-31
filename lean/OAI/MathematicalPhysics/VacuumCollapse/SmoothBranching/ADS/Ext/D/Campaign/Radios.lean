module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Bus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Furnace

/-!
# Earlier effective operators for an era

ADS `dann`. Names for the operators prior to the axial elimination,
in the era we're preparing. We need a main variant (toggled short
layers, with all rules for a furnace) and also a side variant
(including longer layers).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Stage E.Engine

variable [Request] [Design] [Forecast] [Block] [Script] [Cast]

class Radios where
  main [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Oracle
  /-- Side density. -/
  setback [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Air → MF → MF
  /-- Side Hamiltonian. -/
  dawn [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Air → MF → OH

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign
