module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Carrier
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Rosette
public import OAI.NumberTheory.Langlands.AbelOp
public import OAI.NumberTheory.Langlands.MeasuredOp

/-!
# Tips at all donors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable (W : Hanger g)

def Tip (b : Estate W.street) : Prop :=
  ∀ d hd, Service.Rosette (m := .direct) (g := g)
    _ (W.Q d hd) (b.a d hd) (.id W.B.R.N.op)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger
