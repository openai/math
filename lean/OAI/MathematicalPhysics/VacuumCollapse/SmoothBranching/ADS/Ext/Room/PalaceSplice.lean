module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.PalaceField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCalendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAir
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenWage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.PlateWire

/-!
# Splicing on the far side

See ADS "Renewal of compact equations". The proposal carries both
metric and optical data. Here are general wages for it, separate
from demonstrating the layered-equation precision after mixing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Stage Stage.Scenario Silo

variable [Request] [Design] [Forecast] [Block]
variable [Aperture] [Vista] [Bell] [AlmanacTables] [Script] [Cast]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0
local notation "z" => Calendar.slip 1

/--
Wages for splicing. Also specified in the private lanes, where
the proposal means "no change".
-/
class Splice [TrayBed] [TrayPlate] [Far] : Prop where
  gross [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Warden.Gross ((y).x * c 99.95) hall (y).time venue (5 - (y).X⁻¹) Far.g
  price [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v x) :
    Price (3 * (y).year.P 31) (Far.g v x - TrayBed.g v x)
  support [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v x)
      (off : lane ≠ .main ∨ hall.level x ≤ hall.d ^ s 630) :
    Far.g v x = TrayBed.g v x

  edit [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Plate.Edit hall y TrayPlate.p Far.heat
  paid [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v) :
    Plate.Paid (3 * (y).year.P 31) (Far.heat v)
  zero [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v) (u : Plate.Pt K)
      (off : lane ≠ .main ∨ hall.level u.1 ≤ hall.d ^ s 630) :
    Far.heat v u = 0

/-- Later in the same phase, wages for the marker. -/
class Latter [OutPlate] [FarMark] : Prop where
  tag [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Plate.FarTag hall z OutPlate.p FarMark.far

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
