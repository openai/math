module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Saga
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.WaxPB

/-!
# Waxing at year's end

Working with the consignment for the new year, now at the zero spectator,
we wax for the benefit of the next step. As at start-up, the coat is
left alone.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Silo Stage Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script] [Cast] [Plate.Rules]
variable [RSky.Lamp]
variable [D.Geo.Widget] [Relay.Press] [Relay.Loom] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]
variable [Relay.Head] [NomNext] [LastBed] [LastPlate]
variable [J.Anchor.Oracle] [J.Trainer.Lease]

attribute [local instance] Scenario.calendar
local notation "r" => Clip.purse

def Wax.leaveYear [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
    (w : Wind (r).active) (p : Plate K) : Wax.Era :=
  Wax.nextYear (J.Ride.front r) (Saga.g w) p (Coat.ofWind w 0)

class WaxBaseExit [D.G.Office] : Prop where
  base [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (w p) (h : Saga.Consign w p) :
    (Wax.leaveYear w p).Base

/-- Required companion to `WaxBaseExit`: precise regularity on
the inlet, and availability of trims. -/
class FolioExit [D.G.Office] : Prop where
  oracle [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (w p) (h : Saga.Consign w p) :
    let e := Wax.leaveYear w p
    e.Warm (e.win e.u (3 * e.u)) e.g ∧ e.Oracle

class WaxExit : Prop where
  finish [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (w p) (h : Saga.Consign w p) :
    let e := Wax.leaveYear w p
    ∃ g' p', e.Earns g' p' (e.prize g') e.reach ∧
      Plate.Handover Plate.Rules.island Plate.day1 hall (Calendar.slip 0) (Calendar.slip 1)
        (LastPlate.p 0) (p' 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
