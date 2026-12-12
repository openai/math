module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Psi
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Geometry.Bins

/-!
# Region of boosted depth

The aperture slopes will be a subset. The statement allows slope down
to 1 (inclusive), slightly beyond the range used in Lemma t:transfer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} (p : Params q)

/-- Horizontal range (in coordinate per degree) and slope range
where the boost is proved. -/
def boostRegion : Set Plane :=
  {P | P 0 / p.k ∈ Set.Icc (1 + 2 * p.eta) (q - 2 * p.eta) ∧
       slope P ∈ Set.Icc 1 p.T}

/-- Boosted depth on the target region, zero off it. -/
def boostDep : Plane → ℝ :=
  p.boostRegion.indicator fun P => p.c * (1 + p.sigma) * p.k * p.psi (P 0 / p.k)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
