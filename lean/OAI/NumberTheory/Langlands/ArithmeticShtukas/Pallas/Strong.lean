module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WorldCore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Big
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Strong

/-! # Actual donors are really good -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]


namespace Pallas

variable [g.ValidBig] (W : Pallas g)

lemma strong (d : Donor W.T.K) (h : d.p ∉ g.S₀) : g.setup.Strong d.p :=
  g.strong d.p h

/-- Really good (the Atrium predicate used in P4). -/
lemma really {o : Outpost W.bg} {l : g.setup.Scope o.p} (h : W.good o l) :
    W.toAtrium.good o l := by
  obtain ⟨d, h⟩ := h
  exact W.good_o d.p d.eval (W.strong d h) _

end Pallas
end OAI.NumberTheory.Langlands.ArithmeticShtukas
