module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Olympus.Remarkable
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Uniform
import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Dresser.DresserClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockDiag
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveDiagActual.DiagActual

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F]
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [HaveStabilizers]
  {g : Config F}

theorem Hanger.available (W : Olympus g) [W.Remarkable] :
    ∃ h : Hanger g, h.toOlympus = W := by
  have := HaveDiagActual.proved
  have := Couture.Dresser.proved
  apply Hanger.of_fold W
  intro L
  exact L.canFold

end OAI.NumberTheory.Langlands.ArithmeticShtukas
