module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.WorldCore
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit.Show

/-! The year show field for a Pallas world. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

variable [VelocityKit.{0}]

namespace Pallas

variable (W : Pallas g)

class ConcertLaw : Prop where
  certified (S) : g.S₀ ⊆ S → (W.pit S).Certified (W.box S)
  showYear (S) : g.S₀ ⊆ S → (W.pit S).YearShow W.gears (W.box S) W.f.tuner

variable [W.ConcertLaw]

theorem certified (S) : g.S₀ ⊆ S → (W.pit S).Certified (W.box S) :=
  ConcertLaw.certified S

theorem showYear (S) : g.S₀ ⊆ S → (W.pit S).YearShow W.gears (W.box S) W.f.tuner :=
  ConcertLaw.showYear S

end Pallas
end OAI.NumberTheory.Langlands.ArithmeticShtukas
