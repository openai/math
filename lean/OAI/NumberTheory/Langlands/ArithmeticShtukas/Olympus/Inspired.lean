module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Olympus.Chamber
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film.Wind
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral.Solo

/-! # Wind and solo laws for a world -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

variable [Serre.Available.{0}] [Brew] [Blend]

namespace Olympus
variable (W : Olympus g)

abbrev Wind (d : Donor W.T.K) (h : d.p ∉ g.S₀) :=
  (W.cantata d h).Wind (W.act d h).R (W.act d h).emb (W.t d h).pod (W.t d h).slots
    (fun x => (W.T.atLevel d.good).mem ((W.T.atLevel d.joined).incl x))

variable [VelocityKit.{0}]

class Inspired : Prop where
  wind (d h) : W.Wind d h
  solo (d h) : (W.t d h).Solo

variable [W.Inspired]

theorem wind (d h) : W.Wind d h := Inspired.wind d h

theorem solo (d h) : (W.t d h).Solo := Inspired.solo (W := W) d h

end Olympus
end OAI.NumberTheory.Langlands.ArithmeticShtukas
