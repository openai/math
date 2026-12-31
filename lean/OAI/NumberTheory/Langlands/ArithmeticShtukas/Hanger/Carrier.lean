module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Routes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Street
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare

/-!
# The horizontal street

Assembled syntax. In particular our year's depot is the bare one,
in direct mode.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture Filter

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable (W : Hanger g)

@[instance_reducible] def street : Street g W.T.K W.bg.N.op where
  D := Emission.bareDepot W.bg.N.op .direct
  q := W.bg.fuel g.setup
  R := W.Rgov
  G := W.G
  traffic := W.traffic
  Q := W.Q
  r := W.rHitch
  h := W.gHitch

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger
