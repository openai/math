module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Power.Steward
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Excellent

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Voltage
import OAI.NumberTheory.Langlands.Law.CoreClosure
import OAI.NumberTheory.Langlands.Law.JoinClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw.SeedLaw.SeedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.RecountLaw.RecountClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.AccoladeLaw.AccoladeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Beat
import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Closure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.BrightClosure

/-! # Wing power -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable (W : Hanger g)


public theorem power [W.Excellent] [W.T.Valid] : W.Power := by
  have := Retrolaw.SeedLaw.proved
  have := Retrolaw.SeedLaw.lengths W.B
  have j : Law.JoinPrinciple W.B.R.N.op := Law.JoinAPI.join (Retrolaw.SeedLaw.seed W.B)
  have := Pair.Illum.RecountLaw.proved
  have := AccoladeLaw.proved j
  have := Supply.standardLaw
  have := RC.HorizontalAPI.proved
  exact W.current W.chorus (W.recognition j W.regSky_bright)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger
