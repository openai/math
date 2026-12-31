module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Entry

/-!
# Nomination for the next step

Its width is still quite cheap for this one. This budget does not
address checkpointing it, which will be shown later in the step.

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

/-- Next nomination budget. -/
class Next [TrayBed] [NomNext] : Prop where
  paid [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Paid ((y).x * c 98) hall (y).time venue (5 - (y).X⁻¹) NomNext.g
  near [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Near hall (y).X NomNext.g
  pair [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (v x) :
    Price ((z).x * (z).page.v 225) (NomNext.g v x - TrayBed.g v x)
  const [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age ≠ 0) (v) :
    NomNext.g v = NomNext.g 0

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden
