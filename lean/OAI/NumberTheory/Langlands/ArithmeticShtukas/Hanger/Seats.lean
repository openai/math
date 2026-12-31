module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Current
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Manager

/-!
# Regular and generic seating
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Supply Gig

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
  {g : Config F}

namespace Hanger
variable (W : Hanger g) {I : Type} {U : UFrame I}

def rSeat (c : County g W.T.K I) (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) (d : Deck U)
    (m : (W.Rgov.script.theme I).Records) :
    Seat W.toPalace W.rsys U :=
  ⟨W.rdress,d,m,x.shape,W.Rgov.rPatch c x,settlementSchedule c.r x⟩

def gSeat (S : Finset Nat.Primes) (s : Stage g.d.N)
    (x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I) (d : Deck U)
    (m : ((W.G S s).script.theme I).Records) :
    Seat W.toPalace (W.gsys S s) U :=
  ⟨W.gdress S s,d,m,x.shape,(W.G S s).gPatch x,settlementSchedule 0 x⟩

end Hanger
end OAI.NumberTheory.Langlands.ArithmeticShtukas
