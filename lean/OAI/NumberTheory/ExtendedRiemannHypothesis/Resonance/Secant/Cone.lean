module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Angular.Defs

/-! Angular integral in the mirror bound. -/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

def coneIntegral : ℝ :=
  ∫ P in {P : Plane | 0 < P 0 ∧ P 0 < P 1}, (P 1 - P 0) ∂angular

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
