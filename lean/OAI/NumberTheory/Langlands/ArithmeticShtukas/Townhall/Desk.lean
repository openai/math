module

public import OAI.NumberTheory.Langlands.ArcRYScale
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Depot
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Actual.Warranty
public import OAI.NumberTheory.Langlands.LatticeModifications.Hours

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Emission

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]

/-- Premises to issue annual tariffs. All fields are proofs; in particular
the resulting tariff does not depend on choices of proofs. -/
structure Townhall (W : Agora g) (c : Census) : Prop where
  basic : c.Basic
  warranty (d : Donor W.T.K) (hd : d.p ∉ g.S₀) :
    (W.act d hd).Warranty W.shop (W.scope d hd) (W.fleet d.p)
  slot (d : Donor W.T.K) (hd : d.p ∉ g.S₀) :
    (warranty d hd).tape.Slot (W.fleet d.p)

namespace Townhall
variable {W : Agora g} {c : Census} (p : Townhall W c)
variable (d : Donor W.T.K) (hd : d.p ∉ g.S₀)

include p

def sash :
    Sash g (W.scope d hd) ((W.scope d hd).moon c.min) :=
  c.sash g _ _ p.basic le_rfl

lemma accepted : (p.sash d hd).Accepted c :=
  c.sash_accepted ..

end Townhall
end OAI.NumberTheory.Langlands.ArithmeticShtukas
