module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStage.Terms
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomCapStageChamber
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Brief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Marshal.Operator
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook

/-!
# Station checkpoint

The condition on real Slate calls on a positive page: when
entering such a page we want the archived stationary through-wall
equilibrium price, for review in the new frame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStage

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Radial Crew Station

open Ext.Stage Radial.Stage Silo Ell Relay

variable [Request] [Design] [Forecast] [Block]
variable [Backdrop] [Vista] [Bell] [Aperture] [AlmanacTables]
variable [Facia] [DawnStock] [Respond]
variable [Brief] [Pen.Press] [Pen.Chief] [Marshal.Display]

def stationArchive (p : Input) (t s : Bus) : Prop :=
  p.lane = .main → p.mark.i ≠ 0 →
    impression
      {x | Facia.treatRaw (imprint p) (Brief.loLedger p t s) x ≤ 8.5}
      (budget p.mark)
      (Brief.reel p t s .slate).seat
      (p.twinMist s)

stage_check stationArchive

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.CapStage
