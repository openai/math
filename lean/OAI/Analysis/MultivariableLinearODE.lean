module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Matrix differential equations in several complex variables

A function satisfying a linear system along each coordinate is analytic
if the coefficient matrices are continuous. A derivative bound first
gives continuity by changing one coordinate at a time.
-/

namespace OAI.Analysis

open OAI.NumberTheory.Transcendence

open Filter Topology Metric Function

variable {ι n : Type*}

private lemma norm_sub_le_of_derivative_growth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : ℂ → E} {z w : ℂ} {M r : ℝ}
    (hM : 0 ≤ M) (small : M * r ≤ 1 / 2)
    (h : ∀ u ∈ closedBall z r,
      ∃ t, HasDerivAt g t u ∧ ‖t‖ ≤ M * ‖g u‖)
    (hw : w ∈ closedBall z r) :
    ‖g w - g z‖ ≤ M * (2 * ‖g z‖) * ‖w - z‖ := by
  have d (u) (hu : u ∈ closedBall z r) : DifferentiableAt ℂ g u :=
    (h u hu).choose_spec.1.differentiableAt
  obtain ⟨b, hb, bound⟩ := (isCompact_closedBall z r).exists_isMaxOn ⟨_, hw⟩
    (f := fun u => ‖g u‖) (fun u hu => (d u hu).continuousAt.norm.continuousWithinAt)
  have zm : z ∈ closedBall z r := mem_closedBall_self ((dist_nonneg).trans hw)
  have der (u) (hu : u ∈ closedBall z r) : ‖deriv g u‖ ≤ M * ‖g b‖ := by
    obtain ⟨t, ht, bnd⟩ := h u hu
    rw [ht.deriv]
    exact bnd.trans (mul_le_mul_of_nonneg_left (bound hu) hM)
  have lips (u) (hu : u ∈ closedBall z r) :=
    (convex_closedBall z r).norm_image_sub_le_of_norm_deriv_le d der zm hu
  have half : ‖g b - g z‖ ≤ 1 / 2 * ‖g b‖ := by
    refine (lips b hb).trans ?_
    rw [mul_right_comm]
    rw [mem_closedBall, dist_eq_norm] at hb
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hb hM).trans small)
      (norm_nonneg _)
  have low : ‖g b‖ ≤ 2 * ‖g z‖ := by linarith [norm_sub_norm_le (g b) (g z)]
  exact (lips w hw).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left low hM) (norm_nonneg _))

variable [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {f : (ι → ℂ) → E} {x : ι → ℂ}

private lemma eventually_norm_sub_update_le_of_derivative_growth (i : ι) {M : ℝ} (hM : 0 < M)
    (h : ∀ᶠ y in 𝓝 x, ∃ t, HasDerivAt (fun z => f (update y i z)) t (y i) ∧
      ‖t‖ ≤ M * ‖f y‖) :
    ∀ᶠ y in 𝓝 x, dist (f (update y i (x i))) (f y) ≤
      M * (2 * ‖f (update y i (x i))‖) * ‖y i - x i‖ := by
  obtain ⟨s, hs, ball⟩ := nhds_basis_closedBall.mem_iff.mp h
  let r := min s ((1 / 2) / M)
  have hr : 0 < r := by unfold r; positivity
  have small : M * r ≤ 1 / 2 := by
    rw [mul_comm, ← le_div_iff₀ hM]
    exact min_le_right _ _
  filter_upwards [closedBall_mem_nhds x hr] with y hy
  have py := (dist_pi_le_iff hr.le).mp hy
  rw [dist_comm, dist_eq_norm]
  have bnd (u : ℂ) (hu : u ∈ closedBall (x i) r) :
      update y i u ∈ closedBall x s := by
    apply closedBall_subset_closedBall (show r ≤ s from min_le_left _ _)
    apply (dist_pi_le_iff hr.le).mpr
    intro j
    by_cases hj : j = i
    · subst j; rw [update_self]; exact hu
    · rw [update_of_ne hj]; exact py _
  simpa using norm_sub_le_of_derivative_growth (g := fun z => f (update y i z)) (z := x i)
    hM.le small (fun u hu => by simpa using ball (bnd u hu)) (py i)

private lemma continuousAt_of_partialDerivative_growth
    (h : ∀ i : ι, ∃ M > 0, ∀ᶠ y in 𝓝 x, ∃ t,
      HasDerivAt (fun z => f (update y i z)) t (y i) ∧ ‖t‖ ≤ M * ‖f y‖) :
    ContinuousAt f x := by
  suffices aux : ∀ s : Finset ι, ∀ g : (ι → ℂ) → ι → ℂ,
      Tendsto g (𝓝 x) (𝓝 x) → (∀ y j, j ∉ s → g y j = x j) →
      Tendsto (fun y => f (g y)) (𝓝 x) (𝓝 (f x)) by
    exact aux .univ id tendsto_id (by simp)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro g _ hg
    exact tendsto_const_nhds.congr fun y =>
      (congrArg f (funext fun j => hg y j (by simp))).symm
  | insert i s _ ih =>
    intro g hg eq
    let e := fun y => update (g y) i (x i)
    have he := ih e (by simpa using hg.update i (xi := x i) tendsto_const_nhds) (by
      intro y j hj
      by_cases ej : j = i
      · subst j; exact update_self ..
      · simpa only [e, update_of_ne ej] using eq y j (by simp [ej, hj]))
    apply he.congr_dist
    obtain ⟨M, hM, hi⟩ := h i
    apply squeeze_zero' (.of_forall fun _ => dist_nonneg) (hg.eventually (eventually_norm_sub_update_le_of_derivative_growth i hM hi))
    simpa using ((he.norm.const_mul 2).const_mul M).mul
      ((tendsto_pi_nhds.mp hg i).sub_const (x i)).norm

/-- A column satisfying the system in each direction is analytic. -/
public theorem analyticAt_of_matrix_partialDerivatives [Fintype n]
    (A : ι → (ι → ℂ) → Matrix n n ℂ) (v : (ι → ℂ) → n → ℂ)
    (h : ∀ᶠ y in 𝓝 x, ∀ i,
      (∀ k l, ContinuousAt (fun z => A i z k l) y) ∧
      HasDerivAt (fun z => v (update y i z)) (- ((A i y).mulVec (v y))) (y i)) :
    AnalyticAt ℂ v x := by
  classical
  apply Analytic.analyticAt_pi_domain
  filter_upwards [eventually_eventually_nhds.mpr h] with w hw
  refine ⟨continuousAt_of_partialDerivative_growth (fun i => ?_), fun i => (hw.self_of_nhds i).2.differentiableAt⟩
  let L : (n → n → ℂ) →ₗ[ℂ] (n → ℂ) →L[ℂ] n → ℂ :=
    ((Matrix.ofLinearEquiv ℂ).trans
      (Matrix.toLin'.trans LinearMap.toContinuousLinearMap)).toLinearMap
  let B := fun y => L (fun k l => A i y k l)
  have c : ContinuousAt B w :=
    L.continuous_of_finiteDimensional.continuousAt.comp
      (continuousAt_pi.mpr fun k => continuousAt_pi.mpr ((hw.self_of_nhds i).1 k))
  refine ⟨‖B w‖ + 1, by positivity, ?_⟩
  filter_upwards [hw, c.norm.eventually (gt_mem_nhds (lt_add_one _))] with y hy hm
  refine ⟨_, (hy i).2, ?_⟩
  rw [norm_neg]
  exact (B y).le_of_opNorm_le hm.le (v y)

public theorem analyticAt_update (x : ι → ℂ) (i : ι) (z : ℂ) :
    AnalyticAt ℂ (update x i) z := by
  refine AnalyticAt.pi (f := fun j t => update x i t j) fun j => ?_
  by_cases h : j = i
  · simp only [h, update_self]; exact analyticAt_id
  · simp only [update_of_ne h]; exact analyticAt_const

omit [Fintype ι] in
private lemma hasDerivAt_update (x : ι → ℂ) (i : ι) :
    HasDerivAt (update x i) (Pi.single i 1) (x i) := by
  refine hasFDerivAtFilter_pi'.mpr fun j => ?_
  change HasDerivAt (fun z => update x i z j) ((Pi.single i 1 : ι → ℂ) j) (x i)
  by_cases h : j = i
  · simpa [h] using hasDerivAt_id' (x i)
  · simpa [h] using hasDerivAt_const (x i) (x j)

public theorem fderiv_mulVec_of_partialDerivatives [Fintype n]
    (A : ι → Matrix n n ℂ) (v : (ι → ℂ) → n → ℂ)
    (hv : AnalyticAt ℂ v x)
    (h : ∀ i, HasDerivAt (fun z => v (update x i z)) (- ((A i).mulVec (v x))) (x i))
    (q : ι → ℂ) :
    fderiv ℂ v x q = - ((∑ i, q i • A i).mulVec (v x)) := by
  have hd (i) :=
    (hv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ (hasDerivAt_update x i) (by simp)).unique (h i)
  have hq : (∑ i, q i • (Pi.single i 1 : ι → ℂ)) = q := by
    ext; simp [Pi.single_apply]
  conv_lhs => rw [← hq]
  simp_rw [map_sum, map_smul, hd, Matrix.sum_mulVec, Matrix.smul_mulVec, smul_neg,
    Finset.sum_neg_distrib]

end OAI.Analysis
