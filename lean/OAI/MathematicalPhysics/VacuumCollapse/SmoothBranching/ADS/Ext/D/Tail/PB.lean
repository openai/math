module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Awning
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAir
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCalendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenWage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.WardenRepair

/-!
# Start-up wages

After the start-up improvement to reach low depth, here are some
metric wages across the whole domain (including the price of change
from the incoming nomination), a bound relative to a quiet metric
near low depth, and properties of the plate to be used at ingress.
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
local notation "z" => Calendar.slip 1

/-- Basic start-up wages after improvement. -/
class PB [Plate.Rules] [NomNow] [PBFeeds] : Prop where
  plate [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age = 0) :
    Plate.Warm Plate.Rules.vortex ⟨point.toSite, point.hall, point.almanac⟩ hall y PBFeeds.p
  gross [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age = 0) :
    Warden.Gross ((y).x * c 93) hall (y).time venue (5 - (y).X⁻¹) PBFeeds.g
  pair [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age = 0) (v x) :
    Price ((z).x * (z).page.v 225) (PBFeeds.g v x - NomNow.g v x)
  warm [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age = 0)
      (v x) (hx : hall.level x ≤ 100000 * ((y).X ^ 10)⁻¹) :
    Price ((z).x * (z).page.v 227) (PBFeeds.g v x - repairK hall.ann venue x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
