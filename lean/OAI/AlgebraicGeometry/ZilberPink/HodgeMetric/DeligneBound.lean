module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.ApproximateOrbit
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Limited
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Standard

/-!
# The Deligne bound (statement)
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open Groups Nonstandard

@[expose] def bothMu (H : MHS n) : ℝ :=
  both (H.mu (Units.mk0 2 (by norm_num)))

@[expose] def DeligneBound : Prop :=
  ∀ᵂ M, ∀ (i : ★ FI) (d : ★ ℕ) (H : ★ (MHS i)) (k : ★ ℝ),
    Standard d → Huge k → ☆(NearOrbit d H k) → Poly k ☆(bothMu H)

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
