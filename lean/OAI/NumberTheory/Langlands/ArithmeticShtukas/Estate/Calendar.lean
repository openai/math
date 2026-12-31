module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Canvas
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Quay

/-!
# Capsule single-donor comparison output in an Estate
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable {W : Hanger g}

open Tempest

def Course (x : Estate W.street) : Prop :=
  ∀ S, g.S₀ ⊆ S → ∀ (d : Donor W.T.K) hd hp (ha : d.p ∉ S),
    let e := x.chandler d hd hp
    (∀ s, (e.ride S s).Ready) ∧
      ∀ h hs (c : Cumulus W S h hs), c.Capsule → c.Trips e ha

/-- Illumination needed only on the polar skipper. -/
def PoleLit (W : Hanger g) : Prop :=
  ∀ S h hs (c : Cumulus W S h hs), c.Capsule →
    ∀ {M : Type} (R : UFrame M), (c.pole R).Lamp

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate
