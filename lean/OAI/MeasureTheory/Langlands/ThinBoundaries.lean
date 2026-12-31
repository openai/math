module

public import OAI.NumberTheory.Langlands.MatrixLieAlgebra
public import OAI.MeasureTheory.Langlands.HaarProb
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sets with controlled boundary in compact Lie groups

Hypothesis (boundary) of P2 §26, "Cells with controlled boundary".
Measure neighborhoods using exponential coordinates instead of a choice of smooth
metric. Near the identity the distance in any such metric is comparable to the norm of
the local logarithm, uniformly after translation. Thus this gives the same condition up
to a change in constant. Normalization: `B ≥ 1`, so need no upper cutoff on the radius.
-/

@[expose] public section

noncomputable section

namespace OAI.MeasureTheory.Langlands

open NumberTheory.Langlands

open _root_.MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Neighborhood of the boundary, using exponential coordinates of size at most `r`. -/
def boundaryTube (C : Set G) (r : ℝ) : Set G :=
  {g | ∃ X : LieAlg G, ‖X‖ ≤ r ∧ g * LieAlg.exp X ∈ frontier C}

variable [IsCompactLie G] [MeasurableSpace G] [BorelSpace G]

/-- Boundary estimate. -/
structure ThinBoundary (C : Set G) (B γ : ℝ) : Prop where
  measurableSet : MeasurableSet C
  one_le : 1 ≤ B
  pos : 0 < γ
  bound {r : ℝ} (hr : 0 < r) : (haarProb G).real (boundaryTube C r) ≤ B * r ^ γ

/-- The boundary estimate holds for some constants. -/
def HasThinBoundary (C : Set G) : Prop :=
  ∃ B γ, ThinBoundary C B γ

theorem ThinBoundary.hasThinBoundary {C : Set G} {B γ : ℝ}
    (h : ThinBoundary C B γ) : HasThinBoundary C :=
  ⟨_, _, h⟩

end OAI.MeasureTheory.Langlands
