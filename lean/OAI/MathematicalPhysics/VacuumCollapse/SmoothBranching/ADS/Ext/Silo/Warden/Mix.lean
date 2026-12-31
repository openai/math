module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Entry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear

/-!
# Wage after local renewals

Formed before the correction pass.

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

variable [Cast]

/-- Budgets after renewals. -/
class Mix [TrayBed] [MixBed] : Prop where
  paid [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Paid ((y).x * c 99.95) hall (y).time venue (5 - (y).X⁻¹) MixBed.g
  price [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v x) :
    Price (3 * (y).year.P 31) (MixBed.g v x - TrayBed.g v x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden
