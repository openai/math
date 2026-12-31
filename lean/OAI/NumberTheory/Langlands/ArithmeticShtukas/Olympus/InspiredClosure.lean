module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Olympus.Inspired
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Olympus.Remarkable
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Olympus.Inspire
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.TimbreClosure

/-! # Wind and solo on a remarkable world -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable [Serre.Available.{0}] [Brew] [Blend]
variable [VelocityKit.{0}] [HaveStabilizers]

theorem Olympus.inspired (W : Olympus g) [W.Remarkable] : W.Inspired := by
  have := TowerCompletionAPI.proved
  have := aria
  exact W.inspire

end OAI.NumberTheory.Langlands.ArithmeticShtukas
