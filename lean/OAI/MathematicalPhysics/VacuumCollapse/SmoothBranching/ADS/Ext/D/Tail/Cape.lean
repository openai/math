module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Awning
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAir
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCalendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.PlateWire
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenWage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial

/-!
# Renewal near low depth: basic wages

At renewal we especially need the part of the annular pocket between
the finest depth cutoff and a shallow upper edge, at the scale set by
the current year. We have a metric proposal (`CapeHands.g`) and an edit
to the plate's Hamiltonian (`CapeHands.heat`), to enable renewal here.

Cost, width and symmetry guarantees, and confinement to below that edge.
The full mix combines these proposals with changes elsewhere. Separate
wages (including equation accuracy) address low depth at that point.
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

/-- Wages for the low-depth part of renewal. -/
class Cape [TrayBed] [TrayPlate] [CapeHands] : Prop where
  gross [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Warden.Gross ((y).x * c 99.95) hall (y).time venue (5 - (y).X⁻¹) CapeHands.g
  price [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v x) :
    Price (3 * (y).year.P 31) (CapeHands.g v x - TrayBed.g v x)
  edit [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Plate.Edit hall y TrayPlate.p CapeHands.heat
  paid [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v) :
    Plate.Paid (3 * (y).year.P 31) (CapeHands.heat v)
  support [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v x)
      (hx : 9 * (y).dial.a ≤ hall.level x) :
    CapeHands.g v x = TrayBed.g v x
  zero [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v) :
    ∀ z ∈ Plate.slit, 9 * (y).dial.a ≤ hall.level z.1 → CapeHands.heat v z = 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
