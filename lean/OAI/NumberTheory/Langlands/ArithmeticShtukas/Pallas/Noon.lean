module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Diurnal
public import OAI.NumberTheory.Langlands.LatticeModifications.Physical
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Debit

/-!
# Slot supply for a world
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas


open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable (W : Pallas g)

open Slot
variable [VelocityKit.{0}] [W.toAtrium.Physical]
    [HaveKinematics] [Rates.StageAPI.{0}]
    [∀ p : Nat.Primes, Fr.API p] [∀ p : Nat.Primes, Cyc.PotentialLaw p] [Digit.ShellAPI]

lemma diurnal (ok : g.setup.OkLie)
    (fam : ∀ d h, (W.scope d h).FamilyLaw)
    (height : ∀ d h, (W.scope d h).HeightLaws)
    (plays : ∀ d h, (W.o d h).vocal.Playbill (W.o d h).choir (W.mixer d h))
    (ref : ∀ d h {U m}, (W.mixer d h).watch U m → (W.cantata d h).Refrain U m) :
    W.Diurnal := by
  intro d h a
  refine ⟨_, supply_fleet ok (W.scope d h).kinematics (fam d h) (height d h)
    (W.rigorous d.p), ?_⟩
  exact diary_admits (W.member d.p d.eval) (plays d h) (ref d h)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas
