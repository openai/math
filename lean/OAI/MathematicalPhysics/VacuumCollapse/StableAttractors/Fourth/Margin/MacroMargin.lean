module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

/-- A positive clearance margin, not smaller than any fixed negative
power of the main scale. -/
@[expose] public def Margin (δ : ℋ ℝ) : Prop := Ev (0 < δ ∧ δ ≤ 1) ∧ Ep.K.Lo 0 δ

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
