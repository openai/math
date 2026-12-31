module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive.Ledger
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Archive.Cone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Days

/-!
# Archive guarantees from year logistics

These are the guarantees we need to apply the archive in each
step of the iteration. Inputs to the archive algorithm like the
amendments are provided separately in the course of the step.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

open Stage Silo Stage.Scenario Archive

attribute [local instance] Scenario.calendar
open Calendar (slip)

variable [Request] [Design] [Forecast] [Block] [Rules]

structure Guarantee [Zoom] (d : Date) (a : Hall K) (y : Slip) : Prop where
  weather : Weather d a y
  store : Store d a y
  funded : Funded a y

class Foundation [Aperture] [Vista] [Bell] [AlmanacTables] [Script] [Cast] : Prop where
  today [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Guarantee day0 hall (slip 0)
  tomorrow [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Guarantee day1 hall (slip 1)
  tune [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Tune hall
  upgrade [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Upgrade day0 day1 hall (slip 0) (slip 1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate
