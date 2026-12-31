module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Purchaser
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready

/-!
# Station readiness upon seating

Low law interface.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Emission Couture Stereo Cuisine.Tide

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {W : Palace S} {X : WireSys W.bg.N}
  {p : Nat.Primes} {e : (W.B.prime p).Eval} {l : S.Scope p} {a : S.QuakeShape}

namespace Seat

variable (P : Seat W X U)

abbrev dim (S : FieldSetup F) := fun _ : ℕ => S.clock.totalDim
abbrev series (t : Twin) := P.career t.face

abbrev tidal (t : Twin) :=
  Ready (x := P.years) U P.buttons (dim S) t P.m

end Seat

structure Shoulder (W : Palace S) : Prop where
  ready {I : Type} {U : UFrame I} {X : WireSys W.bg.N}
      {P : Seat W X U} {t : Twin}
      (h : P.Seated) (g : t.Good) (c : P.deck.Covers t.face) :
    P.tidal t ∧ (P.series t).Runs

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
