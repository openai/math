module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Excellent
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Prepared

/-! # Excellent Palace shortcut instances

See `Prepared`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

variable [VelocityKit.{0}]

namespace Agora

variable (W : Agora g) [W.Excellent]

instance : W.B.Valid := Palace.Excellent.valid (W := W.toPalace)
instance : W.Practiced := Palace.Excellent.practiced (W := W.toPalace)
instance : W.Clean := Palace.Excellent.clean (W := W.toPalace)

end Agora
end OAI.NumberTheory.Langlands.ArithmeticShtukas
