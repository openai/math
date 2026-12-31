module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cabaret.GProgram
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Agency
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Shoulder
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Executed
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Grow
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Amber
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Room
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional.Sheen

/-!
# Local appointment organization inputs

One-day services used in window preparation and credential sale.
Their use is isolated to the proof; `AmberLaw` itself has no mention of them.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply Gig
open _root_.Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]

def Bazaar (W : Agora g) (L : Daylight g.setup) : Prop :=
  ∀ {I J : Type} {U : UFrame I} {V : UFrame J}
    {X : WireSys W.bg.N} {P : Seat W.toPalace X U}
    {z : Booking W.toPallas (fun _ => X) U V} {s fc j},
    Kiosk L P z s fc j → Exhibitor L P z s fc j

variable [Vacuum.VacuumKit]
variable (W : Hanger g) (L : Daylight g.setup)

structure Training : Prop where
  exec : W.Executed
  rkey : W.hall.Keyed W.rlook
  gkey (S r) : W.hall.Keyed (W.glook S r)
  sell : Bazaar W.toAgora L
  ready : W.YearReady
  sheen : Sheen g
  agency : Agency W.toAtrium L
  shoulder : Shoulder W.toPalace
  gov : Cabaret.Government L W.toPallas

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Regional
