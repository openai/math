module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Sky
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air

/-!
# Windrose of the regular government
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable (W : Hanger g)

@[instance_reducible]
def windrose : Windrose.Air g W.T.K where
  f := W.regSky
  mode := .direct
  bureau := W.Rgov.bureau
  buttons := W.Rgov.buttons

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger
