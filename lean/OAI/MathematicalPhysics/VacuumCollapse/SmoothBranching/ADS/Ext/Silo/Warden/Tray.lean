module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Entry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Mounted
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Store

/-!
# Tray wages

Ingress of the actual soft metric, before the updates of the step.
The secular drift has a bit of slack to accommodate those updates.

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
local notation "z" => Calendar.slip 1

variable [Cast]

/-- Budgets for the incoming soft metric. -/
class Tray [NomNow] [TrayBed] [Home] : Prop where
  paid [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Paid ((y).x * c 93) hall (y).time venue (5 - (y).X⁻¹) TrayBed.g
  slack [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Drift venue TrayBed.g (hall.err / 4 - (y).X⁻¹)
  pair [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v x) :
    Price ((y).x * (y).page.v 221) (TrayBed.g v x - NomNow.g v x)
  pair_zero [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age = 0) (v x) :
    Price ((z).x * (z).page.v 225) (TrayBed.g v x - NomNow.g v x)
  warm [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
      (v x) (hx : hall.level x ≤ 100000 * ((y).X ^ 10)⁻¹) :
    Price ((z).x * (z).page.v 227) (TrayBed.g v x - repairK hall.ann venue x)
  const [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age ≠ 0) (v) :
    TrayBed.g v = TrayBed.g 0
  mount [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age ≠ 0) :
    Mounted (TrayBed.g 0) (Home.bed point Hand.old) point.almanac.time.inherited

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden
