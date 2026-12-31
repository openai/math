module

public import OAI.Analysis.VectorCalculus.Definition
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Weak incompressibility -/

namespace OAI.Analysis

@[expose] public section
namespace VectorCalculus
open _root_.MeasureTheory
open scoped ContDiff

/-- A locally integrable vector field with zero distributional divergence.
The pairing here is bilinear even for complex fields. -/
structure Solenoidal {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (u : V d → V d 𝕜) : Prop where
  loc : LocallyIntegrable u volume
  eq : ∀ φ : V d → 𝕜, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, dot (u x) (grad φ x)) = 0

end VectorCalculus

end

end OAI.Analysis
