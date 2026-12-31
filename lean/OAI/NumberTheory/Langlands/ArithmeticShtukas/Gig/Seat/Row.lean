module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat

/-! # Row seat -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat
open ArithmeticIntersections Arith LatticeModifications Supply Theme

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {I : Type} {U : UFrame I}
  {W : Palace S} {X : WireSys W.bg.N}

def row (P : Seat W X U) {I' : Type} {U' : UFrame I'} (f : I' → I) (deck : Deck U') :
    Seat W X U' where
  dress := P.dress
  deck := deck
  m := fun i => P.m (f i)
  f := P.f
  A := fun i => P.A (f i)
  sched := P.sched ∘ f

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat
