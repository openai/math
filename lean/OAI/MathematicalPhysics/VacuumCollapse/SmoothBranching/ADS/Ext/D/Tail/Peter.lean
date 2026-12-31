module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Tender
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Bowl.Wage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial

/-!
# Accuracy and preservation at entry after start-up improvement

Accuracy on entering the passes, and exact comparison with
pre-improvement data away from low depth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc Stage Silo

open Ultra Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script] [Cast]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

variable [D.Geo.Widget] [Relay.Press] [Relay.Loom] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]
variable [T.Glide.Early] [RSky.Lamp]

set_option quotPrecheck false in
local notation "slack" => (3 * (1e7 * (y).dial.a))

class Peter [NomNow] [TrayBed] [TrayPlate] [TrayCoat] [Tender] : Prop where
  entry [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    (y).age = 0 → Bowl.EntryHere
  far [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age = 0) (v x) :
    slack ≤ hall.level x → TrayBed.g v x = Tender.g v x
  phase [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age = 0) (v) :
    ∀ z ∈ Plate.slit, slack ≤ hall.level z.1 → (TrayPlate.p v).S z = (Tender.p v).S z
  graph [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age = 0) (v) :
    ∀ z ∈ Plate.slit, slack ≤ hall.level z.1 → (TrayPlate.p v).H z = (Tender.p v).H z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
