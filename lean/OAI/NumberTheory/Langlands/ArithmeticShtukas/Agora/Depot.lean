module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtriumDepot
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WorldCore

/-! # World syntax: slot equipment -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

structure Agora (g : Config F) extends Pallas g, Palace g.setup

namespace Agora

variable (W : Agora g) (d : Donor W.T.K) (h : d.p ∉ g.S₀)

abbrev road : (W.act d h).A.S.Routes := W.highway d.p d.eval
abbrev knob : (W.act d h).R.door.Knob (W.act d h).emb W.M0 := W.knobAll d.p d.eval
lemma bright : (W.act d h).R.Bright := W.brightAll d.p d.eval

end Agora
end OAI.NumberTheory.Langlands.ArithmeticShtukas
