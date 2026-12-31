module

public import OAI.Analysis.VectorCalculus.DifferentialOperators
public import OAI.Analysis.Calculus.JointSpatial.TimeDependence

/-! # Time regularity of spatial operators

Two transfer lemmas: continuity in time (with spatial derivatives);
commuting the operator with a time derivative (given commutation
with `fderiv`, e.g. by `Calculus.JointSpatial.CxTime.deriv_fderiv`).
-/

open OAI.Analysis.Calculus.JointSpatial OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.NormEstimates

namespace OAI.Analysis

public section
open scoped ContDiff

namespace VectorCalculus
open scoped FastVector FastNormed

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {E F : Type*}
  [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]
  {D : (V d → E) → V d → F} {A : Fin d → E →L[𝕜] F} {C : ℝ}

lemma SpatialContDiffOn.diffOp {T : Type*} [TopologicalSpace T]
    {f : T → V d → E} {U : Set (T × V d)} {k l : ℕ∞ω}
    (hf : SpatialContDiffOn k f U) (h : IsDiffOp D A C) (hk : l + 1 ≤ k) :
    SpatialContDiffOn l (fun t => D (f t)) U := by
  simp_rw [funext (h.clm_eq _)]
  exact (hf.fderiv hk).postcomp _ (diffCLM A).contDiff

lemma IsDiffOp.hasDerivR (h : IsDiffOp D A C)
    {f g : ℝ → V d → E} {I : Set ℝ} {x : V d}
    (hd : HasDerivR (fun t => fderiv ℝ (f t) x) (fun t => fderiv ℝ (g t) x) I) :
    HasDerivR (fun t => D (f t) x) (fun t => D (g t) x) I := by
  simp_rw [h.clm_eq]
  exact hd.map (diffCLM A)

end VectorCalculus

end

end OAI.Analysis
