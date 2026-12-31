module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton
public import OAI.Analysis.PotentialTheory.BiotSavart.KernelProof.ProofBase
import OAI.Analysis.Calculus.Gevrey.Calculus
import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.Analysis.VectorCalculus.Identities
import OAI.Analysis.VectorCalculus.DifferentialOperators
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Construction and estimates of the kernels
-/

open OAI.Analysis.Calculus.Gevrey OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates
open OAI.Analysis.VectorCalculus

namespace OAI.Analysis.PotentialTheory

@[expose] public noncomputable section

open Set Metric _root_.MeasureTheory Filter
open scoped Topology ContDiff

namespace BiotSavart.KernelProof

open scoped FastNormed FastVector

/-!
## Radial calculations for the modified Newtonian kernel

The mass of `newtonError` is a difference of endpoint radial fluxes:
we apply the fundamental theorem of calculus to a smooth function
constant at both ends.
-/

section

variable {L r : ℝ} {x : R3}

def profile (L r : ℝ) :=
  (4 * Real.pi * r)⁻¹ * if 0 < L then newtonCut (r / L) else 1

def slope (L r : ℝ) := deriv (profile L) r / r

def flux (L r : ℝ) := 4 * Real.pi * (r ^ 3 * slope L r)

private theorem inner (h : L ≤ 0 ∨ r < L / 4) :
    profile L r = (4 * Real.pi * r)⁻¹ := by
  rcases le_or_gt L 0 with hL | hL
  · simp [profile, hL.not_gt]
  have hr := h.resolve_left hL.not_ge
  rw [profile, ite_eq_left hL, newtonCut, Real.smoothTransition.one_of_one_le, mul_one]
  have : r / L ≤ 1 / 4 := (div_le_iff₀ hL).mpr (by linarith)
  linarith

private theorem outer (hL : 0 < L) (hr : 3 * L / 8 < r) :
    profile L r = 0 := by
  rw [profile, ite_eq_left hL, newtonCut, Real.smoothTransition.zero_of_nonpos, mul_zero]
  have : 3 / 8 ≤ r / L := (le_div_iff₀ hL).mpr (by linarith)
  linarith

theorem newtonianPotential_near (h : L ≤ 0 ∨ ‖x‖ < L / 4) :
    newtonKernel L x = newtonKernel 0 x :=
  (inner h).trans (inner (.inl le_rfl)).symm

theorem newtonianPotential_far (hL : 0 < L) (hx : 3 * L / 8 < ‖x‖) :
    newtonKernel L x = 0 := outer hL hx

private theorem gevreyAt_profile (L) (hr : 0 < r) : GevreyAt (profile L) r := by
  have h : 4 * Real.pi * r ≠ 0 := by positivity
  refine ((gevreyAt_const.mul gevreyAt_id).inv h).mul ?_
  split
  · exact (gevreyAt_const.sub (gevreyAt_const.mul (gevreyAt_id.div_const _))).smoothTransition
  · exact gevreyAt_const

private theorem deriv_smooth {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f r) :
    ContDiffAt ℝ ∞ (deriv f) r :=
  (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

private theorem slope_smooth (L) (hr : 0 < r) :
    ContDiffAt ℝ ∞ (slope L) r :=
  (deriv_smooth (gevreyAt_profile L hr).contDiffAt).div contDiffAt_id hr.ne'

private theorem flux_smooth (L) (hr : 0 < r) :
    ContDiffAt ℝ ∞ (flux L) r :=
  contDiffAt_const.mul ((contDiffAt_id.pow 3).mul (slope_smooth L hr))

private theorem inner_nhds (h : L ≤ 0 ∨ r < L / 4) :
    ∀ᶠ t in 𝓝 r, L ≤ 0 ∨ t < L / 4 :=
  h.elim (fun hL => Eventually.of_forall fun _ => .inl hL)
    (fun hr => (gt_mem_nhds hr).mono fun _ => Or.inr)

theorem slope_near (h : L ≤ 0 ∨ r < L / 4) (hr : 0 < r) :
    slope L r = -(4 * Real.pi * r ^ 3)⁻¹ := by
  have he : profile L =ᶠ[𝓝 r] fun t => (4 * Real.pi * t)⁻¹ :=
    (inner_nhds h).mono fun _ => inner
  have hd := ((hasDerivAt_id' r).const_mul (4 * Real.pi)).fun_inv
    (show 4 * Real.pi * r ≠ 0 by positivity)
  rw [slope, he.deriv_eq, hd.deriv]
  field_simp

theorem flux_inner (h : L ≤ 0 ∨ r < L / 4) (hr : 0 < r) :
    flux L r = -1 := by
  rw [flux, slope_near h hr]
  field_simp

theorem flux_outer (hL : 0 < L) (hr : 3 * L / 8 < r) :
    flux L r = 0 := by
  have he : profile L =ᶠ[𝓝 r] 0 := (lt_mem_nhds hr).mono fun _ => outer hL
  simp [flux, slope, he.deriv_eq]

private theorem gevreyAt_newtonianPotential (L) (hx : x ≠ 0) : GevreyAt (newtonKernel L) x :=
  (gevreyAt_profile L (norm_pos_iff.mpr hx)).comp (gevreyAt_id.norm hx)

theorem newtonianPotential_smooth (L) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (newtonKernel L) x :=
  (gevreyAt_newtonianPotential L hx).contDiffAt

theorem newtonianPotential_grad_eq (L) (hx : x ≠ 0) :
    grad (newtonKernel L) x = slope L ‖x‖ • x :=
  grad_radial hx (gevreyAt_profile L (norm_pos_iff.mpr hx)).differentiableAt.hasDerivAt

private theorem newtonianPotential_trace (L) (hx : x ≠ 0) :
    newtonError L x = deriv (slope L) ‖x‖ * ‖x‖ + 3 * slope L ‖x‖ := by
  have he : grad (newtonKernel L) =ᶠ[𝓝 x] (fun y => slope L ‖y‖ • y) :=
    (eventually_ne_nhds hx).mono fun _ => newtonianPotential_grad_eq L
  have hp := norm_pos_iff.mpr hx
  have hd := (slope_smooth L hp).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (fun y => slope L ‖y‖) x :=
    hd.comp _ (differentiableAt_id.norm ℝ hx)
  have hi : coordDivergence (fun y => y) x = 3 := by simp [coordDivergence, partialDeriv_id]
  rw [newtonError, ite_eq_right hx, ← coordDivergence_grad
    ((newtonianPotential_smooth L hx).of_le (by decide)),
    coordDivergence_op.congr he, coordDivergence_smul
      (u := fun y => y) hd' differentiableAt_id, hi, advect_eq_dot,
    grad_radial hx hd.hasDerivAt, dot_smul_right, dot_self]
  field_simp

theorem newtonError_radial (L) :
    newtonError L = fun x => deriv (flux L) ‖x‖ / (4 * Real.pi * ‖x‖ ^ 2) := by
  funext x
  by_cases hx : x = 0
  · simp [newtonError, hx]
  have hr := norm_pos_iff.mpr hx
  have hd := (slope_smooth L hr).differentiableAt (by simp)
  have h := (((hasDerivAt_id' ‖x‖).fun_pow 3).fun_mul hd.hasDerivAt).const_mul (4 * Real.pi)
  rw [newtonianPotential_trace L hx, eq_div_iff (by positivity)]
  unfold flux
  rw [h.deriv]
  ring

private theorem dflux_inner (h : L ≤ 0 ∨ r < L / 4) (hr : 0 < r) :
    deriv (flux L) r = 0 := by
  have he : flux L =ᶠ[𝓝 r] fun _ => -1 :=
    (inner_nhds h).mp ((lt_mem_nhds hr).mono fun _ ht ht' => flux_inner ht' ht)
  simp [he.deriv_eq]

private theorem dflux_outer (hL : 0 < L) (hr : 3 * L / 8 < r) :
    deriv (flux L) r = 0 := by
  have he : flux L =ᶠ[𝓝 r] fun _ => 0 :=
    (lt_mem_nhds hr).mono fun _ => flux_outer hL
  simp [he.deriv_eq]

theorem error_inner (h : L ≤ 0 ∨ ‖x‖ < L / 4) :
    newtonError L x = 0 := by
  by_cases hx : x = 0
  · simp [hx, newtonError]
  simp only [newtonError_radial, dflux_inner h (norm_pos_iff.mpr hx), zero_div]

theorem error_free (hL : L ≤ 0) : newtonError L = 0 := funext fun _ => error_inner (.inl hL)

theorem error_outer (hx : 3 * L / 8 < ‖x‖) : newtonError L x = 0 := by
  rcases le_or_gt L 0 with hL | hL
  · exact error_inner (.inl hL)
  simp only [newtonError_radial, dflux_outer hL hx, zero_div]

theorem support_error (L) :
    Function.support (newtonError L) ⊆ closedBall 0 (3 * L / 8) := by
  intro x hx
  rw [mem_closedBall_zero_iff]
  exact le_of_not_gt fun h => hx (error_outer h)

theorem error_compact (L) : HasCompactSupport (newtonError L) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (3 * L / 8))
    (support_error L)

private theorem dflux_integral (hL : 0 < L) :
    ∫ t in Ioi (0 : ℝ), deriv (flux L) t = 1 := by
  have ha : 0 < L / 8 := by positivity
  have hab : L / 8 ≤ L := by linarith
  have hs (t) (ht : t ∈ uIcc (L / 8) L) : ContDiffAt ℝ ∞ (flux L) t := by
    rw [uIcc_of_le hab] at ht
    exact flux_smooth L (ha.trans_le ht.1)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (show Ioc (L / 8) L ⊆ Ioi 0 from fun _ ht => ha.trans ht.1)]
  · rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_deriv_eq_sub' _ rfl
      (fun t ht => (hs t ht).differentiableAt (by simp))
      (fun t ht => (deriv_smooth (hs t ht)).continuousAt.continuousWithinAt),
      flux_inner (.inr (by linarith)) ha, flux_outer hL (by linarith)]
    ring
  · rintro t ⟨ht, ht'⟩
    rcases le_or_gt t (L / 8) with h | h
    · exact dflux_inner (.inr (by linarith)) ht
    have : L < t := not_le.mp fun e => ht' ⟨h, e⟩
    exact dflux_outer hL (by linarith)

theorem shell_three : shellC 3 = 4 * Real.pi := by
  rw [shellC, measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one,
    one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  push_cast
  ring

theorem error_integral (hL : 0 < L) : ∫ x, newtonError L x = 1 := by
  rw [newtonError_radial, integral_fun_norm_addHaar _
    (fun r => deriv (flux L) r / (4 * Real.pi * r ^ 2)),
    show Module.finrank ℝ R3 = 3 by simp [R3, V],
    nsmul_eq_mul, smul_eq_mul, ← mul_assoc, ← shellC, shell_three,
    ← integral_const_mul, ← dflux_integral hL]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  change _ * (t ^ 2 * _) = _
  field_simp

end

/-!
## Kernel estimates

For the potential, use the qualitative Gevrey calculus on a compact
annulus and the scaling identity. For Biot–Savart and Leray, differentiate.
Uniformity in coefficient field matters for choosing constants.
-/

/-- Scaling principle for Green-type kernels. -/
theorem dilate_jetNorm {k : ℕ} {C B r : ℝ} {x : R3} {f g : R3 → ℝ} (hr : 0 < r)
    (h : JetBoundAt k 2 C⁻¹ f (r⁻¹ • x) B)
    (eq : ∀ y, g (r • y) = r⁻¹ * f y) :
    JetBoundAt k 2 (r / C) g x (B / r) := by
  have j := h.precomp_smul (by positivity)
    (show r⁻¹ * (r / C) ≤ C⁻¹ by rw [div_eq_mul_inv, inv_mul_cancel_left₀ hr.ne'])
  have h' := j.const_smul r⁻¹
  rw [Real.norm_of_nonneg (by positivity), mul_comm _ B, ← div_eq_mul_inv] at h'
  exact h'.congr (.of_forall fun y => by dsimp only; rw [smul_eq_mul, ← eq, smul_inv_smul₀ hr.ne'])

private theorem newtonianPotential_bound :
    ∀ᶠ C in atTop, RieszBound 2 C newtonKernel := by
  let S : Set R3 := closedBall 0 1 \ ball 0 (1 / 4)
  have hk : IsCompact S := (isCompact_closedBall ..).diff isOpen_ball
  have hg (N) : GevreyOn (newtonKernel N) S := by
    intro x hx
    exact gevreyAt_newtonianPotential N fun e => hx.2 (by rw [e]; exact mem_ball_self (by norm_num))
  filter_upwards [eventually_ge_atTop 1, (hg 0).eventually_jetOn hk,
    (hg 1).eventually_jetOn hk] with C hC h0 h1
  refine ⟨hC, fun L {x} hx k => ?_, newtonianPotential_near, newtonianPotential_far⟩
  have xp := norm_pos_iff.mpr hx
  have cp := zero_lt_one.trans_le hC
  rw [show 2 - ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv]
  have scale (r N : ℝ) (hj : JetBoundOn k 2 C⁻¹ (newtonKernel N) S C)
      (hi : ‖x‖ ≤ r) (lo : r / 4 ≤ ‖x‖) :
      JetBoundAt k 2 (‖x‖ / C) (newtonKernel (r * N)) x (C / ‖x‖) := by
    have hr := xp.trans_le hi
    have hs : r⁻¹ • x ∈ S := by
      unfold S
      rw [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt,
        norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hr, le_inv_mul_iff₀ hr]
      exact ⟨by simpa, by rwa [mul_one_div]⟩
    exact ((dilate_jetNorm hr (hj _ hs) (newtonKernel_scale hr N)).shrink
      (div_le_div_of_nonneg_right hi cp.le)).weaken (div_le_div_of_nonneg_left cp.le xp hi)
  by_cases h : L ≤ 0 ∨ ‖x‖ < L / 4
  · have j := scale ‖x‖ 0 (h0 k) le_rfl (by linarith)
    rw [mul_zero] at j
    exact j.congr ((continuous_norm.continuousAt.eventually (inner_nhds h)).mono
      fun _ hy => newtonianPotential_near hy)
  push Not at h
  rcases le_or_gt ‖x‖ L with hi | hi
  · simpa only [mul_one] using scale L 1 (h1 k) hi h.2
  · refine (JetBoundAt.zero.weaken (by positivity)).congr ?_
    have : 3 * L / 8 < ‖x‖ := by linarith [h.1]
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds this)] with y hy
    exact newtonianPotential_far h.1 hy

section Diff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {D : (R3 → E) → R3 → F} {A : Fin 3 → E →L[ℝ] F}

attribute [local instance] kernel

private theorem bound_map_three {s C} {K : ℝ → R3 → E} (h : RieszBound s C K)
    (T : E →L[ℝ] F) (ht : ‖T‖ ≤ 3) :
    RieszBound s (3 * C) (fun L x => T (K L x)) :=
  bound_map h T (le_mul_of_one_le_left h.pos.le (by norm_num))
    (mul_le_mul_of_nonneg_right ht h.pos.le)

private theorem bound_comp_three {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s C} {K : ℝ → R3 → X →L[ℝ] E} (h : RieszBound s C K)
    (T : E →L[ℝ] F) (ht : ‖T‖ ≤ 3) :
    RieszBound s (3 * C) (fun L x => T ∘L K L x) :=
  bound_map_three (F := X →L[ℝ] F) h (T.postcomp (σ := RingHom.id ℝ) X)
    ((ContinuousLinearMap.norm_postcomp_le T).trans ht)

theorem diff_bound {s C} {K : ℝ → R3 → E} (h : RieszBound s C K) (hD : IsDiffOp D A) :
    RieszBound (s - 1) (3 * (64 * C ^ 2)) (fun L => D (K L)) := by
  have he (g) : D g = fun x => diffCLM A (fderiv ℝ g x) := funext (hD.clm_eq g)
  simp only [he]
  exact bound_map_three h.fderiv (diffCLM A) (by simpa using hD.norm_diffCLM)

end Diff

section Vector

variable {𝕜 : Type} [RCLike 𝕜] {F : Type} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedSpace ℝ F]

/-- Use a vector pairing on a real kernel. -/
def realOp (B : V 3 𝕜 →L[𝕜] V 3 𝕜 →L[𝕜] F) : R3 →L[ℝ] V 3 𝕜 →L[ℝ] F :=
  (B.bilinearRestrictScalars ℝ).comp (ofRealVec 𝕜)

theorem realOp_norm {B : V 3 𝕜 →L[𝕜] V 3 𝕜 →L[𝕜] F} (h : ‖B‖ ≤ 1) :
    ‖realOp B‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans ?_
  rw [ContinuousLinearMap.norm_bilinearRestrictScalars]
  exact ProductBound.le_one h (norm_nonneg _) norm_ofRealVec_le_one

end Vector

attribute [local instance] kernel

private theorem grad_bound :
    ∀ᶠ C in atTop, RieszBound 1 C (fun L => grad (newtonKernel L)) := by
  obtain ⟨C, h⟩ := newtonianPotential_bound.exists
  have h' := diff_bound h grad_op
  norm_num at h'
  filter_upwards [eventually_ge_atTop _] with C' hC'
  exact bound_mono h' hC'

private theorem biotSavart_bound :
    ∀ᶠ C in atTop, ∀ {𝕜 : Type} [RCLike 𝕜], RieszBound 1 C (bsKernel (𝕜 := 𝕜)) := by
  filter_upwards [grad_bound] with C h 𝕜 _
  exact bound_map_one h _ (realOp_norm norm_crossCLM_le)

private theorem leray_bound :
    ∀ᶠ C in atTop, ∀ {𝕜 : Type} [RCLike 𝕜], RieszBound 0 C (lerayKernel (𝕜 := 𝕜)) := by
  obtain ⟨C, h⟩ := biotSavart_bound.exists
  filter_upwards [eventually_ge_atTop (3 * (64 * C ^ 2))] with C' hC' 𝕜 _
  have kd := kd_bound (h (𝕜 := 𝕜))
  rw [sub_self] at kd
  refine bound_mono (bound_comp_three kd (diffCLM curlCoeff) ?_) hC'
  simpa using (curl_op (𝕜 := 𝕜)).norm_diffCLM

private theorem error_bound :
    ∀ᶠ C in atTop, ∀ {L : ℝ}, 0 < L → ∀ k,
      JetBoundOn k 2 (L / C) (newtonError L) univ (C / L ^ 3) := by
  obtain ⟨A, h⟩ := grad_bound.exists
  let C := 3 * (64 * A ^ 2)
  have hd : RieszBound 0 C (fun L => coordDivergence (grad (newtonKernel L))) := by
    simpa using diff_bound h coordDivergence_op
  have := hd.pos
  filter_upwards [eventually_ge_atTop (64 * C)] with B hB L hL k x _
  have hb : 0 < B := lt_of_lt_of_le (by positivity) hB
  rcases lt_or_ge ‖x‖ (L / 4) with hx | hx
  · refine (JetBoundAt.zero.weaken (by positivity)).congr ?_
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact error_inner (.inr hy)
  have hx' : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hx)
  refine (((hd.jetNorm L hx' k).shrink ?_).weaken ?_).congr ?_
  · calc
      _ ≤ L / (4 * C) := div_le_div_of_nonneg_left hL.le (by positivity) (by linarith)
      _ = (L / 4) / C := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hx this.le
  · rw [zero_sub, Real.rpow_neg (norm_nonneg x), Real.rpow_natCast]
    rw [← div_eq_mul_inv]
    calc
      _ ≤ C / (L / 4) ^ 3 := by gcongr
      _ = 64 * C / L ^ 3 := by field_simp; ring
      _ ≤ _ := by gcongr
  · filter_upwards [eventually_ne_nhds hx'] with y hy
    rw [newtonError, ite_eq_right hy, coordDivergence_grad
      ((newtonianPotential_smooth L hy).of_le (by norm_cast))]

theorem estimates : NewtonEstimates newtonC := by
  refine Classical.epsilon_spec (Eventually.exists (f := (atTop : Filter ℝ)) ?_)
  filter_upwards [newtonianPotential_bound, error_bound, biotSavart_bound, leray_bound, grad_bound]
    with C h herr hb hl hg
  refine ⟨h, herr, hb, ?_, hl⟩
  intro 𝕜 _
  exact bound_map_one hg _ (realOp_norm norm_dotCLM_le)

theorem newtonianPotential_pos : 0 < newtonC := estimates.newtonKernel.pos

section

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

def scaleId : ℝ →L[ℝ] E →L[ℝ] E :=
  ContinuousLinearMap.lsmul ℝ ℝ

theorem scaleId_norm : ‖scaleId E‖ ≤ 1 := by
  refine (scaleId E).opNorm_le_bound zero_le_one fun c => ?_
  rw [one_mul]
  exact (scaleId E c).opNorm_le_bound (norm_nonneg c) (fun v => (norm_smul c v).le)

theorem newtonianPotential_bound_clm : RieszBound 2 newtonC (newtonCLM E) :=
  bound_map_one estimates.newtonKernel (scaleId E) (scaleId_norm E)

end

theorem error_smooth (L) : ContDiff ℝ ∞ (newtonError L) := by
  rcases le_or_gt L 0 with hL | hL
  · rw [error_free hL]
    exact contDiff_const
  · exact contDiff_iff_contDiffAt.mpr fun x =>
      contDiffAt_infty.mpr fun k => (estimates.newtonError hL k x trivial).smooth

end BiotSavart.KernelProof

end

end OAI.Analysis.PotentialTheory
