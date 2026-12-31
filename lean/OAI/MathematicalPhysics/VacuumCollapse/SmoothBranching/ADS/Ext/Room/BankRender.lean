module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Docket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Brief
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Factory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.BankKick

/-!
# Rendering the synthetic calculations

Calls for checkpoints in ADS `rattach` (renewal). These are single-year
calls in years later than year zero. Render the ledgers and packet solver
data against the real getters in `Brief`; this is for upper and lower
geometries, and with spectator set to zero. Also give exact print data
compatibility (important since raw renewal can involve discrete choices
in relay geometry).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Silo Harbor Station Stage Stage.Scenario
attribute [local instance] Scenario.calendar

variable [Request] [Design] [Forecast] [Block]
variable [Bell] [Aperture] [Vista] [AlmanacTables]
variable [D.Geo.Widget] [Relay.Press] [T.Disk.Engine] [Inset] [Brief]

structure Packet.Picture [Zoom] (p : Packet) (u : Hy Input) (t s : Hy Bus) : Prop where
  print [UIdx] : p.now.print = imprint u
  hi : (p.now.hiLedger 0).Link (Brief.hiLedger u t s)
  lo : (p.now.loLedger 0).Link (Brief.loLedger u t s)
  link {k : Case} : k.Regular → (p.docket k).Link 0 0 (Brief.reel u t s k)

variable [T.Glide.Early] [RSky.Lamp] [Morn] [Shed]
variable [Backdrop] [DawnStock] [Ell.KRespond] [Script] [Cast]

/-- Picture at an incoming checkpoint after year zero. -/
class Curtain [NomNow] : Prop where
  picture [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → (Calendar.slip 0).age ≠ 0 →
      singlePacket.Picture point Cast.token Hand.old

/-- Picture at an outgoing checkpoint. -/
class Supper [NomNext] [NewStock] [Written] : Prop where
  picture [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    lane = .main → tomorrowPacket.Picture point.next Hand.incoming Written.new

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room
