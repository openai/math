module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Now
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomSun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Shade

/-!
# Exact comparison patches in nomination

On the main lane the nomination used for exposures must coordinate
with the other wave stages. Arrange for exact agreement wherever the
selectors are full and the retention of quiet geometry does not get
in the way.

`Patch` is the information available when making a nomination,
`Stamp` checkpoints the selectors at the end of that step,
`OldPatch` is the information after regenerating from checkpoint.
See also `Now`, `Next`, `Keep` (metric budgets).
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

variable [Cast] [Harbor.Morn] [Harbor.Shed]
  [Room.Station.Backdrop] [Room.Station.DawnStock] [Ell.KRespond]

/-- Comparison patches in the new nomination. -/
class Patch [Room.Shade] [NomNext] : Prop where
  upper [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main)
      (v x) (hx : 20000 * ((y).X ^ 10)⁻¹ ≤ hall.level x) (a : 0.8 ≤ Room.Shade.upper x) :
    NomNext.g v x = sun v x
  lower [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main)
      (v x) (hx : 20000 * ((y).X ^ 10)⁻¹ ≤ hall.level x)
      (a : Room.Shade.upper x ≤ 0.2) (b : 0.8 ≤ Room.Shade.lower x) :
    NomNext.g v x = twinMist x

/-- Checkpointing selectors. -/
class Stamp [Archive] [Room.Shade] [Written] : Prop where
  upper [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main) :
    Models Room.Shade.upper (Archive.upper point.next Written.new)
  lower [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hl : lane = .main) :
    Models Room.Shade.lower (Archive.lower point.next Written.new)

/-- Comparison patches now, having reconstructed selectors. -/
class OldPatch [Archive] [NomNow] : Prop where
  upper [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age ≠ 0)
      (hl : lane = .main) (v x) (hx : 20000 * ((y).oldX ^ 10)⁻¹ ≤ hall.level x)
      (a : 0.8 ≤ upperK x) :
    NomNow.g v x = sun 0 x
  lower [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age ≠ 0)
      (hl : lane = .main) (v x) (hx : 20000 * ((y).oldX ^ 10)⁻¹ ≤ hall.level x)
      (a : upperK x ≤ 0.2) (b : 0.8 ≤ lowerK x) :
    NomNow.g v x = baseMist x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden
