module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Days
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.PlateWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Awning

/-!
# Incoming plate guarantees

Access to reference and mixed phase, with support and axial controls,
and an exact integral in the low region in post-start-up years.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Silo Stage Stage.Scenario D.Tail

variable [Request] [Design] [Forecast] [Block]
  [Aperture] [Vista] [Bell] [AlmanacTables]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

/-- What is obtained on reading the plate at a stage. -/
class Portal [Gallery] [Script] [Cast] [PBFeeds] [TrayPlate] : Prop where
  ready [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Ready hall y TrayPlate.p
  start [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age = 0) :
    TrayPlate.p = PBFeeds.p
  static [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age ≠ 0)
      (v) : TrayPlate.p v = TrayPlate.p 0
  tagged [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age ≠ 0) :
    ∃ far sky, Tagged hall y (TrayPlate.p 0) far sky ∧
      Image day0 Hand.old (TrayPlate.p 0) far sky
  compass [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age ≠ 0) :
    ∃ Y, Compass hall y (TrayPlate.p 0) Y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate
