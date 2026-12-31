module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAir
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCalendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Awning

/-!
# The tray at low depth

Coupling to the incoming data from the tail gluing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open Ultra Stage Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

open D.Tail

variable [Cast]

/-- Coupling of the incoming metric to the low-depth reconstruction. -/
class Wing [TrayBed] [PBFeeds] [ArcticSleeve] : Prop where
  pb [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age = 0) :
    TrayBed.g = PBFeeds.g
  arctic [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age ≠ 0)
      (v x) (lo : 1e-7 * Hall.collar (y).X ≤ hall.level x)
      (hi : hall.level x ≤ 500 * ((y).X ^ 10)⁻¹) :
    TrayBed.g v x = ArcticSleeve.g x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden
