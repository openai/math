module

public import OAI.Analysis.Calculus.JetBounds.Derivative
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-!
# Special functions

Direct estimates by composition/product with
Gevrey weights. Includes Gevrey-2 cutoff functions at explicit radius.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.Calculus

@[expose] public noncomputable section

open Filter Set
open scoped Topology ContDiff NormEstimates.FastNormed

namespace JetBounds

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k : ℕ} {σ r A : ℝ} {x : E} {S : Set E}

section Inv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
variable {f : E → 𝕜}

theorem jetAt_inv (hf : ContDiffAt ℝ k f x) {a : ℝ} (ha : 0 < a)
    (hx : jetSeminorm k σ r f x + a ≤ ‖f x‖) :
    JetBoundAt k σ r (fun y => (f y)⁻¹) x (a⁻¹) := by
  have hp : 0 < ‖f x‖ := (add_pos_of_nonneg_of_pos jetSeminorm_nonneg ha).trans_le hx
  have hn := norm_pos_iff.mp hp
  have hs : ContDiffAt ℝ k (fun y => (f y)⁻¹) x := hf.inv hn
  refine ⟨hs, ?_⟩
  let J := jetNorm k σ r (fun y => (f y)⁻¹) x
  have hm : JetBoundAt k σ r (fun y => f x • (f y)⁻¹) x (‖(1 : 𝕜)‖ + jetSeminorm k σ r f x * J) := by
    refine ((JetBoundAt.const (1 : 𝕜)).sub ((jetAt_center hf).mul (contDiffAt_jetAt hs))).congr ?_
    filter_upwards [hf.continuousAt.eventually_ne hn] with y hy
    simp [sub_mul, hy]
  rw [← one_div, le_div_iff₀' ha, ← add_le_add_iff_left (jetSeminorm k σ r f x * J)]
  change jetSeminorm k σ r f x * J + a * J ≤ _
  rw [← add_mul, add_comm _ (1 : ℝ)]
  refine (mul_le_mul_of_nonneg_right hx (jetNorm_nonneg ..)).trans ?_
  simpa only [jetNorm_const_smul _ hs, norm_one] using hm.le

theorem jetAt_inv_half (hf : ContDiffAt ℝ k f x) {a : ℝ} (ha : 0 < a) (hx : a ≤ ‖f x‖)
    (hh : jetSeminorm k σ r f x ≤ a / 2) :
    JetBoundAt k σ r (fun y => (f y)⁻¹) x (2 / a) := by
  rw [← inv_div]
  exact jetAt_inv hf (by positivity) (by linarith)

theorem JetBoundAt.inv_shrink (hf : JetBoundAt k σ r f x A) {a : ℝ} (ha : 0 < a) (hx : a ≤ ‖f x‖) :
    JetBoundAt k σ (a / (2 * A) * r) (fun y => (f y)⁻¹) x (2 / a) := by
  have hb := hx.trans hf.norm_le
  have hA := ha.trans_le hb
  refine jetAt_inv_half hf.smooth ha hx ?_
  refine (jetSeminorm_shrink
    (by positivity) ((div_le_one (by positivity)).mpr (by linarith))).trans ?_
  exact (mul_le_mul_of_nonneg_left hf.hle (by positivity)).trans (by field_simp; exact le_rfl)

theorem BoundedContDiffOn.inv (hf : BoundedContDiffOn k f S)
    {a : ℝ} (ha : 0 < a) (hx : ∀ x ∈ S, a ≤ ‖f x‖) :
    BoundedContDiffOn k (fun x => (f x)⁻¹) S := by
  obtain ⟨B, hB⟩ := hf
  have h : JetBoundOn k 1 (a / (2 * max 1 B) * 1) (fun x => (f x)⁻¹) S (2 / a) :=
    fun x h => ((hB x h).weaken (le_max_right ..)).inv_shrink ha (hx x h)
  exact h.bcOn (by positivity)

end Inv

section Exp

private lemma iter_cexp (i : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ i Complex.exp z‖ ≤ Real.exp z.re := by
  have he : ContDiffAt ℂ i Complex.exp z := Complex.contDiff_exp.contDiffAt
  rw [← he.restrictScalars_iteratedFDeriv, Function.comp_apply,
    ContinuousMultilinearMap.norm_restrictScalars, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_eq_iterate, Complex.iter_deriv_exp, Complex.norm_exp]

private lemma jetNorm_cexp_aux (z : ℂ) (hr : 0 ≤ r) :
    JetBoundAt k σ r Complex.exp z (Real.exp (r + z.re)) := by
  refine ⟨Complex.contDiff_exp.contDiffAt, ?_⟩
  rw [Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Real.sum_le_exp_of_nonneg hr (k + 1)) (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => mul_le_mul ?_ (iter_cexp i z) (norm_nonneg _) (by positivity)
  rw [jetWeight, max_eq_right hr]
  gcongr
  exact Real.self_le_rpow_of_one_le (by exact_mod_cast i.factorial_pos) (le_max_left ..)

theorem jetAt_cexp {f : E → ℂ} (hf : ContDiffAt ℝ k f x) :
    JetBoundAt k σ r (fun y => Complex.exp (f y)) x
      (Real.exp (jetSeminorm k σ r f x + (f x).re)) :=
  (jetNorm_cexp_aux _ jetSeminorm_nonneg).comp' hf le_rfl

theorem jetAt_exp {f : E → ℝ} (hf : ContDiffAt ℝ k f x) :
    JetBoundAt k σ r (fun y => Real.exp (f y)) x (Real.exp (jetSeminorm k σ r f x + f x)) := by
  have h := (jetNorm_cexp_aux (k := k) (σ := σ) (f x)
    (show 0 ≤ jetSeminorm k σ r f x from jetSeminorm_nonneg)).comp'
    (f := Complex.ofRealCLM ∘ f)
    (Complex.ofRealCLM.contDiff.comp_contDiffAt x hf)
    ((jetSeminorm_map (r := r) Complex.ofRealCLM hf).trans (by simp))
  simpa [← Complex.ofReal_exp] using h.map_of_le_one Complex.reCLM (by simp)

theorem JetBoundAt.cexp {f : E → ℂ} (hf : JetBoundAt k σ r f x A) :
    JetBoundAt k σ r (fun y => Complex.exp (f y)) x (Real.exp A) :=
  (jetAt_cexp hf.smooth).weaken (Real.exp_le_exp.mpr (by
    rw [add_comm]
    refine le_trans ?_ hf.le
    rw [jetNorm_eq]
    gcongr
    exact Complex.re_le_norm _))

theorem JetBoundOn.cexp {f : E → ℂ} (hf : JetBoundOn k σ r f S A) :
    JetBoundOn k σ r (fun y => Complex.exp (f y)) S (Real.exp A) :=
  fun x hx => (hf x hx).cexp

theorem BoundedContDiffOn.cexp {f : E → ℂ} (hf : BoundedContDiffOn k f S) :
    BoundedContDiffOn k (fun y => Complex.exp (f y)) S :=
  ⟨_, JetBoundOn.cexp hf.bound⟩

theorem JetBoundAt.exp {f : E → ℝ} (hf : JetBoundAt k σ r f x A) :
    JetBoundAt k σ r (fun y => Real.exp (f y)) x (Real.exp A) :=
  (jetAt_exp hf.smooth).weaken (Real.exp_le_exp.mpr (by
    rw [add_comm]
    refine le_trans ?_ hf.le
    rw [jetNorm_eq]
    gcongr
    exact le_abs_self _))

theorem JetBoundOn.exp {f : E → ℝ} (hf : JetBoundOn k σ r f S A) :
    JetBoundOn k σ r (fun y => Real.exp (f y)) S (Real.exp A) :=
  fun x hx => (hf x hx).exp

theorem BoundedContDiffOn.exp {f : E → ℝ} (hf : BoundedContDiffOn k f S) :
    BoundedContDiffOn k (fun y => Real.exp (f y)) S :=
  ⟨_, JetBoundOn.exp hf.bound⟩

end Exp
end

section Trig
open Complex

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {σ r : ℝ} {x : E}

theorem jetAt_phase {φ : E → ℝ} (hφ : ContDiffAt ℝ k φ x) :
    JetBoundAt k σ r (fun y => exp (I * ↑(φ y))) x (Real.exp (jetSeminorm k σ r φ x)) := by
  have hg : ContDiffAt ℝ k (fun y => (φ y : ℂ)) x :=
    ofRealCLM.contDiff.contDiffAt.comp x hφ
  refine (jetAt_cexp (hg.const_smul I)).weaken (Real.exp_le_exp.mpr ?_)
  rw [jetSeminorm_const_smul I hg]
  simp only [norm_I, one_mul, smul_eq_mul, mul_re, I_re, ofReal_im,
    zero_mul, mul_zero, sub_zero, add_zero]
  exact (jetSeminorm_map ofRealCLM hφ).trans (by simp)

theorem jetAt_wave (L : E →L[ℝ] ℝ) {a b : ℝ} (hb : |a| * (max 0 r * ‖L‖) ≤ b) :
    JetBoundAt k σ r (fun y => exp (I * ↑(a * L y))) x (Real.exp b) := by
  refine (jetAt_phase (L.contDiff.contDiffAt.const_smul a)).weaken (Real.exp_le_exp.mpr ?_)
  rw [jetSeminorm_const_smul a L.contDiff.contDiffAt]
  exact (mul_le_mul_of_nonneg_left (jetSeminorm_clm L) (norm_nonneg a)).trans hb

end

section
variable {k : ℕ} {σ x : ℝ}

theorem jetAt_cis :
    JetBoundAt k σ 1 (fun y : ℝ => exp (I * y)) x 3 := by
  simpa only [ContinuousLinearMap.id_apply, one_mul] using
    (jetAt_wave (k := k) (σ := σ) (r := 1) (x := x) (a := 1) (.id ℝ ℝ)
      (by simp)).weaken Real.exp_one_lt_three.le

theorem jetAt_cos : JetBoundAt k σ 1 Real.cos x 3 := by
  simpa [mul_comm I] using (jetAt_cis (k := k) (σ := σ) (x := x)).map_of_le_one reCLM (by simp)

theorem jetAt_sin : JetBoundAt k σ 1 Real.sin x 3 := by
  simpa [mul_comm I] using (jetAt_cis (k := k) (σ := σ) (x := x)).map_of_le_one imCLM (by simp)

end
end Trig

section Powers
open Real

variable {k : ℕ} {σ r : ℝ}

/-- Logarithm on half the radius to zero costs one (besides its value). -/
theorem jetSeminorm_log_half {x : ℝ} (hx : x ≠ 0) : jetSeminorm k σ (|x| / 2) log x ≤ 1 := by
  cases k with
  | zero => simp
  | succ k =>
    have he : max 0 (|x| / 2) = |x| / 2 := max_eq_right (by positivity)
    have hi : JetBoundAt k σ (|x| / 2) (fun y => y⁻¹) x (2 / |x|) :=
      jetAt_inv_half contDiffAt_id (abs_pos.mpr hx) le_rfl (jetSeminorm_id.trans he.le)
    have hd : JetBoundAt k σ (|x| / 2) (fderiv ℝ log) x (2 / |x|) := by
      have h := hi.smul (.const (1 : ℝ →L[ℝ] ℝ))
      rw [norm_one, mul_one] at h
      refine h.congr ?_
      filter_upwards [eventually_ne_nhds hx] with y hy
      rw [(hasDerivAt_log hy).hasFDerivAt.fderiv]
      ext
      exact mul_comm ..
    refine jetSeminorm_le_fderiv.trans ?_
    rw [he]
    exact (mul_le_mul_of_nonneg_left hd.le (by positivity)).trans (by field_simp; exact le_rfl)

theorem jetAt_log_half {x : ℝ} (hx : x ≠ 0) :
    JetBoundAt k σ (|x| / 2) log x (|log x| + 1) :=
  ⟨contDiffAt_log.mpr hx, by
    rw [jetNorm_eq, Real.norm_eq_abs]
    exact add_le_add le_rfl (jetSeminorm_log_half hx)⟩

theorem jetAt_rpow_half {x : ℝ} (hx : 0 < x) (p : ℝ) :
    JetBoundAt k σ (x / 2) (fun y => y ^ p) x (exp |p| * x ^ p) := by
  have h : ContDiffAt ℝ k log x := contDiffAt_log.mpr hx.ne'
  have j := jetAt_exp (k := k) (σ := σ) (r := x / 2)
    (show ContDiffAt ℝ k (fun y => p • log y) x from (contDiffAt_const (c := p)).smul h)
  refine ((j.weaken ?_).congr ?_)
  · rw [jetSeminorm_const_smul p h, rpow_def_of_pos hx, mul_comm (log x), smul_eq_mul,
      ← exp_add, exp_le_exp, Real.norm_eq_abs]
    have hl := jetSeminorm_log_half (k := k) (σ := σ) hx.ne'
    rw [abs_of_pos hx] at hl
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hl) le_rfl
  · filter_upwards [lt_mem_nhds hx] with y hy
    rw [rpow_def_of_pos hy, mul_comm, smul_eq_mul]

private lemma exp_half_le : exp |(1 / 2 : ℝ)| ≤ 2 := by
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    ← inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) (exp_pos _), ← exp_neg]
  exact (by norm_num : (2 : ℝ)⁻¹ ≤ -(1 / 2) + 1).trans (add_one_le_exp _)

theorem jetAt_sqrt_half {x : ℝ} (hx : 0 < x) :
    JetBoundAt k σ (x / 2) sqrt x (2 * sqrt x) := by
  have h := jetAt_rpow_half (k := k) (σ := σ) hx (1 / 2)
  simp_rw [← sqrt_eq_rpow] at h
  exact h.weaken (mul_le_mul_of_nonneg_right exp_half_le (sqrt_nonneg _))

theorem jetAt_invsqrt_half {x : ℝ} (hx : 0 < x) :
    JetBoundAt k σ (x / 2) (fun y => (sqrt y)⁻¹) x (2 * (sqrt x)⁻¹) := by
  have h := jetAt_rpow_half (k := k) (σ := σ) hx (-(1 / 2))
  rw [rpow_neg hx.le, ← sqrt_eq_rpow, abs_neg] at h
  refine (h.weaken (mul_le_mul_of_nonneg_right exp_half_le (by positivity))).congr ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [rpow_neg hy.le, ← sqrt_eq_rpow]
end Powers

/-! ## Cutoffs -/

variable {k : ℕ}

section Glue

private lemma glue_small {x : ℝ} (hx : 0 < x) :
    JetBoundAt k 1 (x / 4) expNegInvGlue x (Real.exp (-(1 / (2 * x)))) := by
  have hv := jetAt_inv (k := k) (σ := 1) (r := x / 4) (x := x) contDiffAt_id
    (show 0 < 3 * x / 4 by positivity)
    (by
      refine (add_le_add_left (jetSeminorm_id_le (by positivity : 0 ≤ x / 4)) _).trans ?_
      simpa [abs_of_pos hx] using (show x / 4 + 3 * x / 4 ≤ x by linarith))
  change JetBoundAt _ _ _ (fun y => y⁻¹) _ _ at hv
  have h := jetAt_exp (σ := 1) (r := x / 4) hv.smooth.neg
  have h' : expNegInvGlue =ᶠ[𝓝 x] fun y => Real.exp (-y⁻¹) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [expNegInvGlue, hy.not_ge]
  refine (h.congr h').weaken (Real.exp_le_exp.mpr ?_)
  rw [jetSeminorm_neg, jetSeminorm, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < x⁻¹)]
  grw [hv.le]
  field_simp
  linarith

private lemma glue_pos {x : ℝ} (hx : 0 < x) :
    JetBoundAt k 2 (1 / 16) expNegInvGlue x 2 := by
  have h := glue_small (k := k) hx
  nth_rw 2 [show (2 : ℝ) = 2 * 1 by ring]
  refine jetAt_of_growth (B := 8) h.smooth (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  intro i hi
  refine (h.iter_le (by positivity) hi).trans ?_
  rw [Real.exp_neg, max_self, Real.rpow_one, Real.rpow_two, one_mul]
  have he := Real.pow_div_factorial_le_exp (1 / (2 * x)) (by positivity) i
  grw [← he]
  rw [inv_div, div_mul_eq_mul_div, div_div, ← mul_pow,
    show 1 / (2 * x) * (x / 4) = 8⁻¹ by field_simp; ring, inv_pow, div_inv_eq_mul, sq, mul_comm]

theorem jetAt_glue (x : ℝ) : JetBoundAt k 2 (1 / 16) expNegInvGlue x 2 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have he : expNegInvGlue =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [gt_mem_nhds hx] with y hy
      exact expNegInvGlue.zero_of_nonpos hy.le
    exact (JetBoundAt.zero.congr he).weaken (by norm_num)
  · have hs : ContDiffAt ℝ k expNegInvGlue 0 := expNegInvGlue.contDiff.contDiffAt
    refine ⟨hs, le_of_tendsto ((continuousAt_jetNorm_of_contDiffAt hs).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))) ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (glue_pos hx).le
  · exact glue_pos hx

private lemma glue_denom (x : ℝ) :
    1 / 9 ≤ expNegInvGlue x + expNegInvGlue (1 - x) := by
  have h : 1 / 9 ≤ expNegInvGlue (1 / 2) := by
    rw [expNegInvGlue, ite_eq_right (by norm_num), Real.exp_neg]
    norm_num
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, ← one_div]
    gcongr
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  refine h.trans ?_
  rcases le_total (1 / 2) x with h | h
  · exact le_add_of_le_of_nonneg (expNegInvGlue.monotone h) (expNegInvGlue.nonneg _)
  · exact le_add_of_nonneg_of_le (expNegInvGlue.nonneg _) (expNegInvGlue.monotone (by linarith))

/-- Uniform Gevrey-2 jet bound on the smooth transition function. -/
theorem jetAt_smoothTransition (x : ℝ) :
    JetBoundAt k 2 (1 / 2048) Real.smoothTransition x 36 := by
  have hrev : JetBoundAt k 2 (1 / 16) (fun y => expNegInvGlue (1 - y)) x 2 := by
    refine (jetAt_glue _).comp' (contDiffAt_const.sub contDiffAt_id) ?_
    exact (jetSeminorm_const_sub contDiffAt_id _).trans_le (jetSeminorm_id_le (by positivity))
  have hd := ((jetAt_glue x).add hrev).inv_shrink (by norm_num : (0 : ℝ) < 1 / 9)
    ((glue_denom x).trans (le_abs_self _))
  unfold Real.smoothTransition
  simp only [div_eq_mul_inv]
  exact (((jetAt_glue x).shrink (by norm_num : (1 : ℝ) / 2048 ≤ _)).mul
    (hd.shrink (by norm_num))).weaken (by norm_num)

end Glue

variable {E : Type*} [NormedAddCommGroup E]

/-- Smooth cutoff, equal to one within radius r around a, zero beyond R (if 0 ≤ r < R).
See `jetAt_cutBall` for a Gevrey bound on scale (R-r)/8192. -/
def cutBall (a : E) (r R : ℝ) (x : E) : ℝ :=
  Real.smoothTransition ((R ^ 2 - ‖x - a‖ ^ 2) / (R ^ 2 - r ^ 2))

variable {a x : E} {r R : ℝ}

theorem cutBall_nonneg : 0 ≤ cutBall a r R x := Real.smoothTransition.nonneg _

theorem cutBall_le_one : cutBall a r R x ≤ 1 := Real.smoothTransition.le_one _

private theorem gap_pos (hr : 0 ≤ r) (hR : r < R) : 0 < R ^ 2 - r ^ 2 :=
  sub_pos.mpr (by gcongr)

theorem cutBall_one (hR : r < R) (hx : dist x a ≤ r) : cutBall a r R x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (gap_pos (dist_nonneg.trans hx) hR), one_mul, ← dist_eq_norm_sub]
  gcongr

theorem cutBall_zero (hr : 0 ≤ r) (hR : r < R) (hx : R ≤ dist x a) : cutBall a r R x = 0 := by
  have := hr.trans hR.le
  apply Real.smoothTransition.zero_of_nonpos
  rw [div_le_iff₀ (gap_pos hr hR), zero_mul, sub_nonpos, ← dist_eq_norm_sub]
  gcongr

theorem tsupport_cutBall (hr : 0 ≤ r) (hR : r < R) :
    tsupport (cutBall a r R) ⊆ Metric.closedBall a R :=
  closure_minimal (fun _ hx => le_of_not_gt fun h => hx (cutBall_zero hr hR h.le))
    Metric.isClosed_closedBall

theorem hasCompactSupport_cutBall [ProperSpace E] (hr : 0 ≤ r) (hR : r < R) :
    HasCompactSupport (cutBall a r R) :=
  (isCompact_closedBall ..).of_isClosed_subset isClosed_closure (tsupport_cutBall hr hR)

variable [InnerProductSpace ℝ E]

theorem contDiff_cutBall : ContDiff ℝ ∞ (cutBall a r R) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).div_const _)

theorem jetSeminorm_norm_sq {σ s : ℝ} (hs : 0 ≤ s) :
    jetSeminorm k σ s (fun y => ‖y - a‖ ^ 2) x ≤ s * (2 * ‖x - a‖ + s) := by
  have hf : JetBoundAt k σ s (fun y => y - a) x (‖x - a‖ + s) := by
    simpa [sub_eq_neg_add, hs] using
      (JetBoundAt.id (k := k) (σ := σ) (r := s)).shift (a := -a) (x := x)
  rw [jetSeminorm, sub_le_iff_le_add, Real.norm_of_nonneg (sq_nonneg _)]
  have he : (fun y => ‖y - a‖ ^ 2) =
      (fun y => innerSL ℝ (y - a) (y - a)) :=
    funext fun _ => (real_inner_self_eq_norm_sq _).symm
  rw [he]
  exact (hf.bilin_one (innerSL ℝ) (norm_innerSL_le ℝ) hf).le.trans (by apply le_of_eq; ring)

theorem jetAt_cutBall (hr : 0 ≤ r) (hR : r < R) :
    JetBoundAt k 2 ((R - r) / 8192) (cutBall a r R) x 36 := by
  rcases le_or_gt (dist x a) R with hx | hx
  · let s := (R - r) / 8192
    have hs : 0 ≤ s := by dsimp [s]; linarith
    have hn : ContDiffAt ℝ k (fun y => ‖y - a‖ ^ 2) x :=
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
    refine (jetAt_smoothTransition _).comp'
      ((contDiffAt_const.sub hn).div_const _) ?_
    have hp := gap_pos hr hR
    rw [show (fun y => (R ^ 2 - ‖y - a‖ ^ 2) / (R ^ 2 - r ^ 2)) =
        (fun y => (R ^ 2 - r ^ 2)⁻¹ •
          (R ^ 2 - ‖y - a‖ ^ 2)) by funext; rw [smul_eq_mul, div_eq_inv_mul],
      jetSeminorm_const_smul _ (contDiffAt_const.sub hn), Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp), inv_mul_le_iff₀ hp]
    rw [jetSeminorm_const_sub hn]
    refine (jetSeminorm_norm_sq hs).trans ?_
    rw [sq_sub_sq, mul_assoc]
    have hlin : 2 * ‖x - a‖ + s ≤ 4 * (R + r) := by
      rw [dist_eq_norm_sub] at hx
      dsimp [s]
      linarith
    grw [hlin]
    exact le_of_eq (by dsimp [s]; ring)
  · exact (JetBoundAt.zero_of_notMem
      (fun h => hx.not_ge (tsupport_cutBall hr hR h))).weaken (by norm_num)

theorem jetOn_cutBall (hr : 0 ≤ r) (hR : r < R) :
    JetBoundOn k 2 ((R - r) / 8192) (cutBall a r R) univ 36 :=
  fun _ _ => jetAt_cutBall hr hR

end JetBounds

end

end OAI.Analysis.Calculus
