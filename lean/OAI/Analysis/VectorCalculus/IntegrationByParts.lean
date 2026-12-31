module

public import OAI.Analysis.VectorCalculus.DifferentialOperators
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Integration by parts in space

Compactly supported first argument, local regularity in the second.
Complex pairings are bilinear. See `VectorCalculus.IsDiffOp.ibp` for the general case.
-/

open OAI.Analysis.NormEstimates

namespace OAI.Analysis

@[expose] public section

open _root_.MeasureTheory
open scoped ContDiff

namespace VectorCalculus
open scoped FastVector FastNormed

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

variable {f : V d → E} {g : V d → F}

section

variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]
  (B : E →L[𝕜] F →L[𝕜] G)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] in
theorem integrable_pair_loc (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : ∀ x ∈ tsupport f, ContinuousAt g x) :
    Integrable (fun x => B (f x) (g x)) := by
  apply Continuous.integrable_of_hasCompactSupport
  · apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ tsupport f
    · exact (B.continuous.comp hf).continuousAt.clm_apply (hg _ hx)
    · apply (continuousAt_const (y := (0 : G))).congr
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp [hy]
  · refine hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_of_local ?_)
    intro x hx
    simp [hx.self_of_nhds]

omit [NormedSpace ℝ G] in
theorem integrable_pair_partialDeriv_left (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hg : ∀ x ∈ tsupport f, ContDiffAt ℝ 1 g x) (i : Fin d) :
    Integrable (fun x => B (partialDeriv i f x) (g x)) :=
  integrable_pair_loc B (contDiff_partialDeriv hf (m := 0) i
    (by simp)).continuous (hasCompactSupport_partialDeriv hc i)
    fun x hx => (hg x (tsupport_partialDeriv_subset i hx)).continuousAt

omit [NormedSpace ℝ G] in
theorem integrable_pair_partialDeriv_right (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hg : ∀ x ∈ tsupport f, ContDiffAt ℝ 1 g x) (i : Fin d) :
    Integrable (fun x => B (f x) (partialDeriv i g x)) :=
  integrable_pair_loc B hf.continuous hc fun x hx =>
    (contDiffAt_partialDeriv (hg x hx) (m := 0) i (by simp)).continuousAt

theorem integral_pair_partialDeriv (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hg : ∀ x ∈ tsupport f, ContDiffAt ℝ 1 g x) (i : Fin d) :
    ∫ x, B (partialDeriv i f x) (g x) = -∫ x, B (f x) (partialDeriv i g x) := by
  symm
  rw [neg_eq_iff_eq_neg]
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (B := B.bilinearRestrictScalars ℝ) (v := unitVec i)
    (integrable_pair_partialDeriv_left B hf hc hg i)
    (integrable_pair_partialDeriv_right B hf hc hg i)
    (integrable_pair_loc B hf.continuous hc fun x hx => (hg x hx).continuousAt)
    (fun x _ => hf.differentiable one_ne_zero x)
    (fun x hx => (hg x hx).differentiableAt one_ne_zero)

theorem integral_pair_coordLaplacian_right (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hg : ∀ x ∈ tsupport f, ContDiffAt ℝ 2 g x) :
    ∫ x, B (f x) (coordLaplacian g x) = -∑ i, ∫ x, B (partialDeriv i f x) (partialDeriv i g x) := by
  have hg' i x hx : ContDiffAt ℝ 1 (partialDeriv i g) x :=
    contDiffAt_partialDeriv (hg x hx) i (by decide)
  simp only [coordLaplacian, map_sum]
  rw [integral_finsetSum, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_pair_partialDeriv B hf hc (hg' i), neg_neg]
  · exact fun i _ => integrable_pair_partialDeriv_right B hf hc (hg' i) i

theorem integral_pair_coordLaplacian (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hg : ∀ x ∈ tsupport f, ContDiffAt ℝ 2 g x) :
    ∫ x, B (coordLaplacian f x) (g x) = ∫ x, B (f x) (coordLaplacian g x) := by
  have f₁ i : ContDiff ℝ 1 (partialDeriv i f) := contDiff_partialDeriv hf i (by decide)
  have g₁ i x hx : ContDiffAt ℝ 1 g x := (hg x (tsupport_partialDeriv_subset i hx)).of_le (by decide)
  rw [integral_pair_coordLaplacian_right B (hf.of_le (by decide)) hc hg]
  simp only [coordLaplacian, map_sum, sum_apply]
  rw [integral_finsetSum, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl fun i _ => integral_pair_partialDeriv B (f₁ i)
      (hasCompactSupport_partialDeriv hc i) (g₁ i) i
  · exact fun i _ => integrable_pair_partialDeriv_left B (f₁ i)
      (hasCompactSupport_partialDeriv hc i) (g₁ i) i

end

theorem integral_partialDeriv_mul {f g : V d → 𝕜} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hg : ∀ x ∈ tsupport f, ContDiffAt ℝ 1 g x) (i : Fin d) :
    ∫ x, partialDeriv i f x * g x = -∫ x, f x * partialDeriv i g x :=
  integral_pair_partialDeriv (.mul 𝕜 _) hf hc hg i

theorem integral_partialDeriv_zero (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin d) :
    ∫ x, partialDeriv i f x = 0 := by
  simpa using integral_pair_partialDeriv (ContinuousLinearMap.lsmul ℝ ℝ).flip hf hc
    (g := fun _ => (1 : ℝ)) (fun _ _ => contDiffAt_const) i

section
variable {F' : Type*} [NormedAddCommGroup F']
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G] [NormedSpace 𝕜 F']
  {D : (V d → F) → V d → F'} {A : Fin d → F →L[𝕜] F'} {C : ℝ}

/-- The formal adjoint identity for any bilinear pairing. -/
theorem IsDiffOp.ibp (hd : IsDiffOp D A C)
    (B : E →L[𝕜] F' →L[𝕜] G)
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hg : ∀ x ∈ tsupport f, ContDiffAt ℝ 1 g x) :
    ∫ x, ∑ i, B (partialDeriv i f x) (A i (g x)) = -∫ x, B (f x) (D g x) := by
  let P i := (B.flip.comp (A i)).flip
  simp_rw [hd.apply, map_sum]
  rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
  · exact Finset.sum_congr rfl fun i _ => integral_pair_partialDeriv (P i) hf hc hg i
  · exact fun i _ => integrable_pair_partialDeriv_right (P i) hf hc hg i
  · exact fun i _ => integrable_pair_partialDeriv_left (P i) hf hc hg i

end

theorem integral_coordDivergence_mul {f : V d → V d 𝕜} {g : V d → 𝕜}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hg : ∀ x ∈ tsupport f, ContDiffAt ℝ 1 g x) :
    ∫ x, coordDivergence f x * g x = -∫ x, dot (f x) (grad g x) := by
  simp only [← dotCLM_apply]
  rw [← grad_op.ibp (dotCLM 𝕜) hf hc hg]
  simp only [coordDivergence, Finset.sum_mul]
  simp [mul_comm]

theorem integral_coordDivergence_zero {f : V d → V d 𝕜}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) : ∫ x, coordDivergence f x = 0 := by
  simpa [grad_op.const] using integral_coordDivergence_mul (g := fun _ => 1) hf hc
    (fun _ _ => contDiffAt_const)

theorem integral_grad_dot {f : V d → 𝕜} {g : V d → V d 𝕜}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hg : ∀ x ∈ tsupport f, ContDiffAt ℝ 1 g x) :
    ∫ x, dot (grad f x) (g x) = -∫ x, f x * coordDivergence g x :=
  coordDivergence_op.ibp (.mul 𝕜 _) hf hc hg

theorem integral_curl_dot {f g : R3 → V 3 𝕜}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hg : ∀ x ∈ tsupport f, ContDiffAt ℝ 1 g x) :
    ∫ x, dot (curl f x) (g x) = ∫ x, dot (f x) (curl g x) := by
  have h := curl_op.ibp (dotCLM 𝕜) hf hc hg
  apply neg_injective
  simp only [← dotCLM_apply]
  rw [← h, ← integral_neg]
  simp only [curl_op.apply, map_sum, sum_apply, curlCoeff_apply, dotCLM_apply,
    ← Finset.sum_neg_distrib]
  have adj (a x y : V 3 𝕜) : -dot (cross a x) y = dot x (cross a y) := by
    rw [dot_comm, ← dot_cross, cross_skew, dot_neg_right, neg_neg]
  simp only [adj]

theorem integral_coordLaplacian_mul {f g : V d → 𝕜} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    (hg : ∀ x ∈ tsupport f, ContDiffAt ℝ 2 g x) :
    ∫ x, coordLaplacian f x * g x = ∫ x, f x * coordLaplacian g x :=
  integral_pair_coordLaplacian (.mul 𝕜 _) hf hc hg

end VectorCalculus

end

end OAI.Analysis
