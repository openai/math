module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Depot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Timbral

/-! # World syntax: the more developed annulus equipment -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

variable [Serre.Available.{0}] [Brew] [Blend]

structure Olympus (g : Config F) extends Agora g where
  t (d : Donor T.K) (h : d.p ∉ g.S₀) : Timbral (toAgora.act d h)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
