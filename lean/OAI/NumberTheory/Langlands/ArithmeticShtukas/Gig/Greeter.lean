module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig.Seat.Beat
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.SoloBox
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Deck

/-!
# Endowment at stationary appointments
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
open ArithmeticIntersections Arith LatticeModifications Supply Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

structure Greeter (W : Palace S) : Prop where
  backs {P : Solo.Stay W} {a : S.QuakeShape} {t : Terrain P.l fun _ => a} :
    (P.pulp t).Viable →
    ∀ {I : Type} {U : UFrame I} {d : Deck U} {g m},
      (P.pulp t).RankDeck g d m →
      (P.role d m).Backs (P.office t U)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gig
