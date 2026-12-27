module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Scalar potentials with discrete logarithmic singularities and growth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open InnerProductSpace Filter Metric MeasureTheory
open scoped Topology ENNReal

namespace BSDSpec.Ports

/-- At a center point: logarithmic singularity of coefficient
(atom, residue) `r`, with regular value `v`. I.e., near the point
the function is given, a.e., by this harmonic-plus-log formula. -/
def Central (P : ℂ → ℝ) (z : ℂ) (r v : ℝ) : Prop :=
  ∃ g : ℂ → ℝ, HarmonicAt g z ∧ g z = v ∧
    P =ᶠ[𝓝 z ⊓ ae volume] fun w => r * Real.log ‖w - z‖ + g w

/-- Everywhere central with the indicated atoms. -/
def Sparks (P : ℂ → ℝ) (r : ℂ → ℝ) : Prop :=
  ∀ z, ∃ v, Central P z (r z) v

/-- Locally finite with at most cubic count. -/
structure Flecks (E : Set ℂ) : Prop where
  finite (R) : (closedBall 0 R ∩ E).Finite
  count : (fun R => ((closedBall 0 R ∩ E).ncard : ℝ)) =O[atTop] fun R => R ^ 3

/-- Discrete logarithmic singularities. Disk mean and absolute
residue mass at most quadratic; atom count at most cubic. -/
structure Crystal (P : ℂ → ℝ) : Prop where
  integrable : LocallyIntegrable P
  growth : (fun R => ∫ z in closedBall 0 R, |P z|) =O[atTop] fun R => R ^ 4
  atoms : ∃ r, Sparks P r ∧ Flecks (Function.support r) ∧
    (fun R => ∑ᶠ z ∈ closedBall 0 R, |r z|) =O[atTop] fun R => R ^ 2

end BSDSpec.Ports

end OAI.NumberTheory.BirchSwinnertonDyer
