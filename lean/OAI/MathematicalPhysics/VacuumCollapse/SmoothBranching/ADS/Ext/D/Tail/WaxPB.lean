module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Buyer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era.Oracle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.JTrainerLease

/-!
# Waxing at startup

Statement of closeout, at year zero. We change the metric and plate
leaving the coat alone.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Silo Stage Stage.Scenario

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista]
variable [Bell] [AlmanacTables] [Script] [Cast] [Plate.Rules]
variable [T.Glide.Early] [RSky.Lamp] [NomNow]
variable [D.Geo.Widget] [Relay.Press] [Relay.Loom] [T.Disk.Engine]
variable [Pen.Press] [Pen.Chief] [D.E.Size] [D.G.Maker]
variable [J.Anchor.Oracle] [J.Trainer.Lease]

attribute [local instance] Scenario.calendar
local notation "y" => Calendar.slip 0

def Wax.beginYear [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
    (g : K → Cloth K) (p : K → Plate K) (f : K → Coat K KC) : Wax.Era where
  pb := true
  print := current.print
  hall := hall
  «y» := y
  z := Calendar.slip 1
  ledger := current.ledger
  ga := J.Trainer.Lease.now
  venue := venue
  fake := 5 - (y).X⁻¹
  u := 1e7 * (y).dial.a
  g := g
  plate := p
  coat := f

class WaxBasePB [D.G.Office] : Prop where
  base [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age = 0)
      {g p f} (h : Buyer g p f) : (Wax.beginYear g p f).Base

/-- Required companion to `WaxBasePB`: availability of trims
in the new program. -/
class FolioPB [D.G.Office] : Prop where
  oracle [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age = 0)
      {g p f} (h : Buyer g p f) : (Wax.beginYear g p f).Oracle

class WaxPB : Prop where
  finish [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] (hy : (y).age = 0)
      {g p f} (h : Buyer g p f) :
    let e := Wax.beginYear g p f
    ∃ g' p', e.Earns g' p' (e.prize g') e.reach ∧
      Plate.Warm Plate.Rules.vortex ⟨point.toSite, point.hall, point.almanac⟩ hall y p'

/-- The operation can also be performed at the turn of a year.
Here is its setup; see separately the actual Exit statement,
which involves more data. -/
def Wax.nextYear [NomNext] [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
    (u : K) (g : Cloth K) (p : Plate K) (f : Coat K KC) : Wax.Era where
  pb := false
  print := ahead.print
  hall := hall
  «y» := Calendar.slip 1
  z := Calendar.slip 2
  ledger _ := ahead.ledger 0
  ga := J.Trainer.Lease.incoming
  venue := venue
  fake := 5 - (y).X⁻¹
  u := u
  g _ := g
  plate _ := p
  coat _ := f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail
