module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WorldCore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mild

/-!
# World tree
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas


open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable (W : Pallas g)

abbrev tree : Orchard.Tree g W.T.K W.bg W.T.unary where
  o d := W.o d.val d.property
  scope d := W.scope d.val d.property
  turn d := W.still d.val d.property

variable [VelocityKit.{0}]

structure TreesTrue : Prop where
  located : W.tree.Located
  fertile {I : Type} {U : UFrame I} {c : County g W.T.K I} {x} :
    c.Mild U x → W.tree.Fertile U c x

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas
