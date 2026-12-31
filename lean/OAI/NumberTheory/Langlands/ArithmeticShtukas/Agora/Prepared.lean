module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Depot
public import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Prepared

/-! # Prepared Palace shortcut instances

On an Agora variable, projection to Atrium goes through Athena, rather than
Palace. Thus to infer `W.Opening`, it is not obvious how `W.Prepared`
could help. This module resolves the issue.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

variable [VelocityKit.{0}]

namespace Agora

variable (W : Agora g) [W.Prepared]

instance : W.Opening := Palace.Prepared.opening (W := W.toPalace)
instance : W.Stocked := Palace.Prepared.stocked (W := W.toPalace)
instance : W.Equipped := Palace.Prepared.equipped (W := W.toPalace)

end Agora
end OAI.NumberTheory.Langlands.ArithmeticShtukas
