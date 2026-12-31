module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Buyer

/-!
# Calibration on a private disk

Interface for entering the start-up depth improvement in a private game
(ADS `tprivate`). The datum we need is the same format as in the main
game. In the private game it's produced by a sequence of calibrations
involving sharp disk probes, a taper interpolation and finally a
smearing correction over an annular collar.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo

open Ultra Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script] [Cast] [Plate.Rules]
variable [T.Glide.Early] [RSky.Lamp] [NomNow]
variable [D.Geo.Widget] [Relay.Press] [Relay.Loom] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

class Private : Prop where
  offer [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    (y).age = 0 → hall.lane ≠ .main → ∃ g p f, D.Tail.Buyer g p f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Fill
