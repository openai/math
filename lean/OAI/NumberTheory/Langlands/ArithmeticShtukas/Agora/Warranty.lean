module

public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Ecology.Warranty
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Prepared
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pallas.Strong

/-!
# Ecological warranty at each eligible donor

Convenience in particular to avoid writing `h.warranty (W := W.toPalace)`
when palace arguments cannot be inferred from a differently-spelled
projection to Atrium in P5.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications
variable {F : Type} [Field F] [NumberField F] {g : Config F} [g.ValidBig]
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable [VelocityKit.{0}]

theorem Agora.dayWarranty (W : Agora g) [W.Prepared]
    {c : Census} (h : W.Ecology c) (d hd) :
    (W.act d hd).Warranty W.shop (W.scope d hd) (W.fleet d.p) :=
  h.warranty (W := W.toPalace) _ (W.strong d hd) d.eval _

end OAI.NumberTheory.Langlands.ArithmeticShtukas
