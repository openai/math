module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Entry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Mounted
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Store

/-!
# Checkpoint after outgoing bed

Here after writing the new state. Nomination field for the next step
and outgoing soft metric have the required smooth realizations from
the bus.

See separately realization of the patch masks.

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

/-- Outgoing budget; reconstructed from the new checkpoint. -/
class Keep [TrayBed] [NomNext] [OutBed] [Archive] [Home] [Written] : Prop where
  paid [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Paid ((z).x * c 75) hall (z).time venue (5 - (y).X⁻¹) (fun _ => OutBed.g)
  price [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (x) :
    Price ((z).x * (z).page.v 225) (OutBed.g x - TrayBed.g 0 x)
  zero [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age = 0) (x) :
    Price ((z).x * (z).page.v 225) (OutBed.g x - venue x)
  nominate [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Mounted (NomNext.g 0) (Archive.nominal point.next Written.new) point.next.almanac.time.inherited
  mount [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Mounted OutBed.g (Home.bed point.next Written.new) point.next.almanac.time.inherited

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden
