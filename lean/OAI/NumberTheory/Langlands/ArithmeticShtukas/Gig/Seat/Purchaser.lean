module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career

/-!
# Era purchasing career for a seated itinerary
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Theme Emission Couture

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {I : Type} {U : UFrame I}

namespace Seat
open Stereo
variable {W : Palace S} {X : WireSys W.bg.N} [Reamp.{0}]

def career (P : Seat W X U) (f : Face) :
    Career W.shop U (fun _ => X) where
  studio _ := ⟨P.look.y,P.look.v⟩
  m := P.m
  f := f

end Seat
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
