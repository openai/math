module

public import OAI.Analysis.Calculus.JetBounds.Definition
public import OAI.Analysis.HeatKernel.Definition
public import OAI.Analysis.VectorCalculus.PartialDerivatives
public import OAI.Analysis.VectorCalculus.Identities
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Scalar Gaussian calculus

We check the heat equation directly, also for complex time. The derivative
estimates are obtained by translating and rescaling into a compact family.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis

@[expose] public noncomputable section

open _root_.MeasureTheory Filter Set
open scoped Topology ContDiff ENNReal Real

namespace HeatKernel.KernelOperators

open RCLike (re)
open scoped FastNormed FastVector

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜]

/-! ## Square root and exponential over `RCLike` -/

variable {z : 𝕜}

theorem ne_of_re_pos (hz : 0 < re z) : z ≠ 0 := by
  rintro rfl
  simp at hz

theorem eventually_re_pos (hz : 0 < re z) : ∀ᶠ w in 𝓝 z, 0 < re w :=
  RCLike.continuous_re.continuousAt.eventually (lt_mem_nhds hz)

private def emb : 𝕜 →+* ℂ where
  toFun := RCLike.map 𝕜 ℂ
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := by simp
  map_mul' x y := by apply Complex.ext <;> simp

private theorem emb_ofReal (x : ℝ) : emb (x : 𝕜) = x := by simp [emb]

private theorem re_emb (x : 𝕜) : (emb x).re = re x := by simp [emb]

private theorem norm_emb (x : 𝕜) : ‖emb x‖ = ‖x‖ := RCLike.norm_to_complex x

private theorem emb_exp (x : 𝕜) : emb (NormedSpace.exp x) = Complex.exp (emb x) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp emb (RCLike.map 𝕜 ℂ).continuous x

theorem norm_exp (x : 𝕜) : ‖NormedSpace.exp x‖ = Real.exp (re x) := by
  rw [← norm_emb, emb_exp, Complex.norm_exp, re_emb]

open scoped ComplexOrder in
theorem sqrt_ofReal {x : ℝ} (hx : 0 ≤ x) : RCLike.sqrt (x : 𝕜) = √x := by
  rw [RCLike.sqrt_of_nonneg (by simpa), RCLike.ofReal_re]

private theorem emb_sqrt (hz : 0 < re z) : emb (RCLike.sqrt z) = (emb z).sqrt := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h | h
  · have he : (re z : 𝕜) = z := by simpa [h] using RCLike.re_add_im z
    rw [← he, sqrt_ofReal hz.le, emb_ofReal, emb_ofReal, ← RCLike.sqrt_complex]
    exact (sqrt_ofReal (𝕜 := ℂ) hz.le).symm
  · exact (Complex.sqrt_map h).symm

theorem sq_sqrt (hz : 0 < re z) : RCLike.sqrt z ^ 2 = z := by
  apply emb.injective
  rw [map_pow, emb_sqrt hz, Complex.sqrt, ← Complex.cpow_mul_nat]
  norm_num

theorem sqrt_ne_zero (hz : 0 < re z) : RCLike.sqrt z ≠ 0 :=
  fun h => (ne_of_re_pos hz) (by rw [← sq_sqrt hz, h]; norm_num)

theorem contDiffAt_sqrt (hz : 0 < re z) :
    ContDiffAt ℝ ∞ RCLike.sqrt z := by
  have hc : AnalyticAt ℂ Complex.sqrt (emb z) :=
    analyticAt_id.cpow analyticAt_const (Or.inl (by rwa [id_eq, re_emb]))
  exact (RCLike.map ℂ 𝕜).contDiff.contDiffAt.comp z
    ((hc.contDiffAt.restrict_scalars ℝ).comp z (RCLike.map 𝕜 ℂ).contDiff.contDiffAt)

theorem hasDerivAt_sqrt (hz : 0 < re z) :
    HasDerivAt RCLike.sqrt (2 * RCLike.sqrt z)⁻¹ z := by
  apply HasDerivAt.of_local_left_inverse (f := (· ^ 2))
    (contDiffAt_sqrt hz).continuousAt
  · simpa using hasDerivAt_pow 2 (RCLike.sqrt z)
  · exact mul_ne_zero (by norm_num) (sqrt_ne_zero hz)
  · exact (eventually_re_pos hz).mono fun _ => sq_sqrt

theorem re_sqrt_pos (hz : 0 < re z) : 0 < re (RCLike.sqrt z) := by
  rw [← re_emb, emb_sqrt hz, Complex.sqrt, Complex.cpow_inv_two_re, re_emb]
  positivity

theorem sqrt_scale (hz : 0 < re z) {r : ℝ} (hr : 0 < r) :
    RCLike.sqrt ((r : 𝕜) ^ 2 * z) = r * RCLike.sqrt z := by
  have hz' : 0 < re ((r : 𝕜) ^ 2 * z) := by
    rw [← RCLike.ofReal_pow]
    simpa using mul_pos (sq_pos_of_pos hr) hz
  have he : RCLike.sqrt ((r : 𝕜) ^ 2 * z) ^ 2 = (r * RCLike.sqrt z) ^ 2 := by
    rw [sq_sqrt hz', mul_pow, sq_sqrt hz]
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right fun hn => ?_
  have h := re_sqrt_pos hz'
  rw [hn, map_neg] at h
  exact (neg_pos.mp h).not_gt (by simpa using mul_pos hr (re_sqrt_pos hz))

/-! ## The normalization -/

def pref (d : ℕ) (z : 𝕜) : 𝕜 := (RCLike.sqrt (4 * π * z))⁻¹ ^ d

theorem re_norm_arg_pos (hz : 0 < re z) : 0 < re (4 * π * z) := by
  simpa using mul_pos (by positivity : 0 < 4 * π) hz

theorem contDiffAt_pref (d : ℕ) (hz : 0 < re z) : ContDiffAt ℝ ∞ (pref d) z :=
  let h := re_norm_arg_pos hz
  (((contDiffAt_sqrt h).comp z (contDiffAt_const.mul contDiffAt_id)).inv
    (sqrt_ne_zero h)).pow d

private theorem deriv_base (hz : 0 < re z) :
    HasDerivAt (fun w : 𝕜 => (RCLike.sqrt (4 * π * w))⁻¹)
      (-1 / (2 * z) * (RCLike.sqrt (4 * π * z))⁻¹) z := by
  have h := re_norm_arg_pos hz
  have hz0 := ne_of_re_pos hz
  have hn := sqrt_ne_zero h
  have hd := ((hasDerivAt_sqrt h).comp z ((hasDerivAt_id' z).const_mul _)).inv hn
  refine hd.congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  rw [sq_sqrt h]

theorem hasDerivAt_pref (d : ℕ) (hz : 0 < re z) :
    HasDerivAt (pref d) (-(d : 𝕜) / (2 * z) * pref d z) z := by
  refine ((deriv_base hz).pow d).congr_deriv ?_
  cases d with
  | zero => simp
  | succ d =>
    simp only [Nat.add_sub_cancel, pref, pow_succ]
    ring

/-! ## The Gaussian -/

theorem gaussianKernel_real (t : ℝ) (x : V d) :
    gaussianKernel t x = (√(4 * π * t))⁻¹ ^ d * Real.exp (-‖x‖ ^ 2 / (4 * t)) := by
  rw [gaussianKernel, RCLike.sqrt_real, Real.exp_eq_exp_ℝ]
  rfl

theorem gaussianKernel_nonneg (t : ℝ) (x : V d) : 0 ≤ gaussianKernel t x := by
  rw [gaussianKernel_real]
  positivity

theorem ofReal_exp (a : ℝ) : (Real.exp a : 𝕜) = NormedSpace.exp (a : 𝕜) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.map_exp (algebraMap ℝ 𝕜) (continuous_algebraMap ℝ 𝕜) a

theorem gaussianKernel_ofReal {t : ℝ} (ht : 0 < t) (x : V d) :
    gaussianKernel (t : 𝕜) x = (gaussianKernel t x : ℝ) := by
  rw [gaussianKernel_real, gaussianKernel]
  have hs := sqrt_ofReal (𝕜 := 𝕜) (by positivity : 0 ≤ 4 * π * t)
  rw [RCLike.ofReal_mul, RCLike.ofReal_pow, RCLike.ofReal_inv, ← hs, ofReal_exp]
  push_cast
  rfl

theorem integral_gaussianKernel_char {w : ℂ} (hw : 0 < re w) (ξ : V d) :
    ∫ x, gaussianKernel w x * Complex.exp ((inner ℝ x ξ : ℂ) * Complex.I) =
      Complex.exp (-w * ‖ξ‖ ^ 2) := by
  let b := (4 * w)⁻¹
  have hb : 0 < b.re := by
    simp [b]
    exact div_pos hw (Complex.normSq_pos.mpr (ne_of_re_pos hw))
  have h (x : V d) :
      gaussianKernel w x = pref d w * Complex.exp (-b * ‖x‖ ^ 2) := by
    rw [gaussianKernel, pref, Complex.exp_eq_exp_ℂ]
    congr 2
    change -(‖x‖ : ℂ) ^ 2 / (4 * w) = -b * ‖x‖ ^ 2
    unfold b
    ring
  simp_rw [h, mul_assoc (pref d w), ← Complex.exp_add, real_inner_comm ξ,
    ← mul_comm Complex.I]
  rw [integral_const_mul,
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb,
    Complex.I_sq,
    show (-1 : ℂ) * ‖ξ‖ ^ 2 / (4 * b) = -w * ‖ξ‖ ^ 2 by
      unfold b
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring,
    show Module.finrank ℝ (V d) = d from finrank_euclideanSpace_fin,
    show (π : ℂ) / b = 4 * π * w by unfold b; rw [div_inv_eq_mul]; ring,
    div_eq_mul_inv, Complex.cpow_nat_mul, ← Complex.sqrt, ← RCLike.sqrt_complex]
  rw [pref, inv_pow]
  exact inv_mul_cancel_left₀ (pow_ne_zero d (sqrt_ne_zero (re_norm_arg_pos hw))) _

theorem integral_gaussianKernel (hz : 0 < re z) : ∫ x : V d, gaussianKernel z x = 1 := by
  let L : 𝕜 →ₗᵢ[ℝ] ℂ :=
    ⟨(RCLike.map 𝕜 ℂ).toLinearMap, norm_emb⟩
  have he (x : V d) : L (gaussianKernel z x) = gaussianKernel (emb z) x := by
    change emb (gaussianKernel z x) = _
    simp only [gaussianKernel, map_mul, map_pow, map_inv₀, emb_sqrt (re_norm_arg_pos hz),
      emb_exp, map_div₀, map_neg, emb_ofReal, map_ofNat,
      RCLike.sqrt_complex, Complex.exp_eq_exp_ℂ]
    rfl
  apply L.injective
  rw [← L.integral_comp_comm]
  simp_rw [he]
  refine Eq.trans ?_ (map_one emb).symm
  have hw : 0 < (emb z).re := by rwa [re_emb]
  simpa using integral_gaussianKernel_char hw (0 : V d)

theorem integrable_gaussianKernel (hz : 0 < re z) : Integrable (gaussianKernel (d := d) z) := by
  by_contra h
  exact one_ne_zero ((integral_gaussianKernel (z := z) hz).symm.trans (integral_undef h))

theorem gaussianKernel_smul (hz : 0 < re z) {r : ℝ} (hr : 0 < r) (x : V d) :
    gaussianKernel ((r : 𝕜) ^ 2 * z) (r • x) = (r ^ d)⁻¹ • gaussianKernel z x := by
  have hr0 : (r : 𝕜) ≠ 0 := by exact_mod_cast hr.ne'
  unfold gaussianKernel
  rw [norm_smul, Real.norm_of_nonneg hr.le, RCLike.ofReal_mul]
  have he : -((r : 𝕜) * ‖x‖) ^ 2 / (4 * (r ^ 2 * z)) = -‖x‖ ^ 2 / (4 * z) := by
    field_simp
  rw [he, mul_left_comm, sqrt_scale (re_norm_arg_pos hz) hr, mul_inv, mul_pow,
    RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv, RCLike.ofReal_pow, inv_pow, mul_assoc]

theorem iteratedPartialDeriv_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (is : List (Fin d)) {r : ℝ} (hr : 0 < r) {n : ℕ}
    {f g : V d → E} (h : ∀ x, f (r • x) = (r ^ n)⁻¹ • g x) (x : V d) :
    iteratedPartialDeriv is f (r • x) = (r ^ (n + is.length))⁻¹ • iteratedPartialDeriv is g x := by
  have he : (fun x => f (r • x)) = _ := funext h
  rw [pow_add, mul_inv_rev, mul_smul,
    ← iteratedPartialDeriv_const_smul, ← he,
      iteratedPartialDeriv_comp_smul, inv_smul_smul₀ (by positivity)]

theorem iteratedPartialDeriv_gaussianKernel_smul (is : List (Fin d))
    (hz : 0 < re z) {r : ℝ} (hr : 0 < r) (x : V d) :
    iteratedPartialDeriv is (gaussianKernel ((r : 𝕜) ^ 2 * z)) (r • x) =
      (r ^ (d + is.length))⁻¹ • iteratedPartialDeriv is (gaussianKernel z) x :=
  iteratedPartialDeriv_scale is hr (gaussianKernel_smul hz hr) x

/-! ## The heat equation -/

private def rad (x : V d) : 𝕜 := -((‖x‖ ^ 2 : ℝ) : 𝕜)

private theorem contDiff_rad : ContDiff ℝ ∞ (rad (d := d) (𝕜 := 𝕜)) :=
  ((RCLike.ofRealCLM (K := 𝕜)).contDiff.comp (contDiff_norm_sq (E := V d) ℝ)).neg

private theorem gaussianKernel_eq (z : 𝕜) (x : V d) :
    gaussianKernel z x = pref d z * NormedSpace.exp (rad x / (4 * z)) := by
  rw [gaussianKernel, pref, rad, RCLike.ofReal_pow]

theorem contDiff_exp : ContDiff ℝ ∞ (NormedSpace.exp : 𝕜 → 𝕜) :=
  contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic x).contDiffAt

theorem contDiff_gaussianKernel (z : 𝕜) : ContDiff ℝ ∞ (gaussianKernel (d := d) z) := by
  rw [funext (gaussianKernel_eq z)]
  exact contDiff_const.mul (contDiff_exp.comp (contDiff_rad.div_const _))

theorem contDiffAt_gaussianKernel (hz : 0 < re z) (x : V d) :
    ContDiffAt ℝ ∞ (Function.uncurry gaussianKernel) (z, x) := by
  have h (w : 𝕜 × V d) : Function.uncurry gaussianKernel w =
      pref d w.1 * NormedSpace.exp (rad w.2 * (4 * w.1)⁻¹) := by
    rw [Function.uncurry_apply_pair, gaussianKernel_eq, div_eq_mul_inv]
  rw [funext h]
  have h0 : 4 * z ≠ 0 := mul_ne_zero (by norm_num) (ne_of_re_pos hz)
  have h' : ContDiffAt ℝ ∞ (fun w => rad w.2 * (4 * w.1)⁻¹) (z, x) :=
    (contDiff_rad.comp contDiff_snd).contDiffAt.mul
      ((contDiffAt_const.mul contDiffAt_fst).inv h0)
  exact ((contDiffAt_pref d hz).comp (f := Prod.fst) (z, x) contDiffAt_fst).mul
    (contDiff_exp.contDiffAt.comp (z, x) h')

theorem partialDeriv_gaussianKernel (z : 𝕜) (i : Fin d) (x : V d) :
    partialDeriv i (gaussianKernel z) x = -(x i : 𝕜) / (2 * z) * gaussianKernel z x := by
  let L := -((RCLike.ofRealCLM (K := 𝕜)).comp (2 • innerSL ℝ x))
  have hd : HasFDerivAt rad L x :=
    ((RCLike.ofRealCLM (K := 𝕜)).hasFDerivAt.comp x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt).neg
  have hL : L (unitVec i) = -(2 * x i) := by
    change -((2 • inner ℝ x (unitVec i) : ℝ) : 𝕜) = _
    simp [two_smul, two_mul, ← dot_eq_inner]
  have hg := (hasDerivAt_exp.comp (rad x : 𝕜)
    ((hasDerivAt_id' (rad x : 𝕜)).div_const (4 * z))).const_mul (pref d z)
  rw [funext (gaussianKernel_eq z)]
  have hi := partialDeriv_eq_of_hasFDerivAt (hg.comp_hasFDerivAt x hd) i
  simp only [Function.comp_def] at hi
  rw [hi, smul_apply, smul_eq_mul, hL]
  ring

private theorem partialDeriv_partialDeriv_gaussianKernel (z : 𝕜) (i : Fin d) (x : V d) :
    partialDeriv i (partialDeriv i (gaussianKernel z)) x =
      (-1 / (2 * z) + (x i : 𝕜) ^ 2 / (4 * z ^ 2)) * gaussianKernel z x := by
  let L : V d →L[ℝ] 𝕜 :=
    (-(1 : 𝕜) / (2 * z)) • RCLike.ofRealCLM.comp (EuclideanSpace.proj i)
  have hL (x : V d) : L x = -(x i : 𝕜) / (2 * z) := by
    simp [L]
    ring
  have he : partialDeriv i (gaussianKernel z) = fun x => L x * gaussianKernel z x :=
    funext fun x => by rw [hL, partialDeriv_gaussianKernel]
  rw [he, partialDeriv_mul i L.differentiableAt
      ((contDiff_gaussianKernel z).differentiable (by decide) x),
    partialDeriv_linear, hL, hL, unitVec_apply, ite_eq_left rfl,
      RCLike.ofReal_one, partialDeriv_gaussianKernel]
  ring

private theorem coordLaplacian_gaussianKernel (z : 𝕜) (x : V d) :
    coordLaplacian (gaussianKernel z) x =
      (-(d : 𝕜) / (2 * z) + (‖x‖ : 𝕜) ^ 2 / (4 * z ^ 2)) * gaussianKernel z x := by
  have h : (‖x‖ : 𝕜) ^ 2 = ∑ i, (x i : 𝕜) ^ 2 := by
    rw [← RCLike.ofReal_pow, ← dot_self]
    simp [dot, sq]
  simp only [coordLaplacian,
    partialDeriv_partialDeriv_gaussianKernel, ← Finset.sum_mul, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_div, ← h]
  ring

theorem hasDerivAt_gaussianKernel (hz : 0 < re z) (x : V d) :
    HasDerivAt (fun w => gaussianKernel w x) (coordLaplacian (gaussianKernel z) x) z := by
  have hn : 4 * z ≠ 0 := mul_ne_zero (by norm_num) (ne_of_re_pos hz)
  have hp := hasDerivAt_pref d hz
  have he := hasDerivAt_exp.comp z
    ((hasDerivAt_const z (rad x : 𝕜)).div ((hasDerivAt_id' z).const_mul 4) hn)
  rw [coordLaplacian_gaussianKernel]
  simp_rw [gaussianKernel_eq]
  refine (hp.mul he).congr_deriv ?_
  simp only [Function.comp_apply, Pi.div_apply, rad, RCLike.ofReal_pow]
  ring

theorem nat_add_le_infty (m n : ℕ) : (m : ℕ∞ω) + n ≤ (∞ : ℕ∞ω) := by
  rw [← Nat.cast_add]
  exact nat_le_infty _

theorem hasDerivAt_iteratedPartialDeriv_gaussianKernel (is : List (Fin d)) (hz : 0 < re z) (x : V d) :
    HasDerivAt (fun w => iteratedPartialDeriv is (gaussianKernel w) x)
      (coordLaplacian (iteratedPartialDeriv is (gaussianKernel z)) x) z := by
  rw [← iteratedPartialDeriv_coordLaplacian is
    ((contDiff_gaussianKernel z).contDiffAt.of_le (nat_add_le_infty _ 2))]
  exact hasDerivAt_iteratedPartialDeriv is
    ((contDiffAt_gaussianKernel hz x).of_le (nat_add_le_infty _ 1))
    (Eventually.of_forall (hasDerivAt_gaussianKernel hz))

/-! ## Decay of differentiated kernels

By scaling it's enough to consider Re z = 1 in a fixed sector.
Localize at x and spatial scale r = (1+‖x‖)⁻¹, and factor out
exp(-‖x‖²/(4z)). What remains is in a compact smooth family,
giving the derivative estimates up to polynomial losses.
-/

private def patch (p : 𝕜 × ℝ × V d) (y : V d) : 𝕜 :=
  gaussianKernel p.1 (p.2.1 • y) *
    NormedSpace.exp (-(inner ℝ p.2.2 y : 𝕜) * (2 * p.1)⁻¹)

private theorem patch_smooth (p : 𝕜 × ℝ × V d) (hp : 0 < re p.1) :
    ContDiffAt ℝ ∞ (Function.uncurry patch) (p, 0) := by
  let a : (𝕜 × ℝ × V d) × V d := (p, 0)
  have h1 : ContDiffAt ℝ ∞ (fun q => gaussianKernel q.1.1 (q.1.2.1 • q.2)) a :=
    (contDiffAt_gaussianKernel hp _).comp (f := fun q => (q.1.1, q.1.2.1 • q.2)) a
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.smul contDiffAt_snd))
  have h2 : ContDiffAt ℝ ∞ (fun q => (inner ℝ q.1.2.2 q.2 : 𝕜)) a :=
    ((RCLike.ofRealCLM (K := 𝕜)).contDiff.comp
      (contDiff_fst.snd.snd.inner ℝ contDiff_snd)).contDiffAt
  exact h1.mul (contDiff_exp.contDiffAt.comp a (h2.neg.mul
    ((contDiffAt_const.mul contDiffAt_fst.fst).inv
      (mul_ne_zero (by norm_num) (ne_of_re_pos hp)))))

private theorem gaussianKernel_patch (z : 𝕜) (r : ℝ) (x y : V d) :
    gaussianKernel z (x + r • y) =
      NormedSpace.exp (rad x / (4 * z)) * patch (z, r, r • x) y := by
  have he : rad (x + r • y) / (4 * z) =
      rad x / (4 * z) + rad (r • y) / (4 * z) + -(inner ℝ (r • x) y : 𝕜) * (2 * z)⁻¹ := by
    simp only [rad, norm_add_sq_real, real_inner_smul_right, real_inner_smul_left]
    push_cast
    ring
  rw [gaussianKernel_eq, he, NormedSpace.exp_add, NormedSpace.exp_add]
  simp only [patch, gaussianKernel_eq]
  ring

private theorem iteratedPartialDeriv_gaussianKernel_patch
    (is : List (Fin d)) (z : 𝕜) (r : ℝ) (x : V d) :
    r ^ is.length • iteratedPartialDeriv is (gaussianKernel z) x =
      NormedSpace.exp (rad x / (4 * z)) • iteratedPartialDeriv is (patch (z, r, r • x)) 0 := by
  have h := iteratedPartialDeriv_comp_smul is (fun v => gaussianKernel z (x + v)) r 0
  rw [smul_zero, iteratedPartialDeriv_comp_add_left, add_zero] at h
  rw [← h, ← iteratedPartialDeriv_const_smul]
  exact congrArg (fun f => iteratedPartialDeriv is f 0) (funext (gaussianKernel_patch z r x))

private theorem patch_bound (is : List (Fin d)) (A : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ z : 𝕜, re z = 1 → ‖z‖ ≤ A → ∀ x : V d,
      ‖iteratedPartialDeriv is (patch (z, (1 + ‖x‖)⁻¹, (1 + ‖x‖)⁻¹ • x)) 0‖ ≤ C := by
  let s : Set (𝕜 × ℝ × V d) :=
    (Metric.closedBall 0 A ∩ {z | re z = 1}) ×ˢ (Icc 0 1 ×ˢ Metric.closedBall 0 1)
  have hs : IsCompact s :=
    ((isCompact_closedBall _ _).inter_right
      (isClosed_eq RCLike.continuous_re continuous_const)).prod
        (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hc : ContinuousOn (fun p => iteratedPartialDeriv is (patch p) 0) s := by
    intro p hp
    have hp' : re p.1 = 1 := hp.1.2
    have h := contDiffAt_uncurry_iteratedPartialDeriv
      (patch_smooth p (by rw [hp']; exact zero_lt_one)) is
      (m := 0) (by rw [zero_add]; exact nat_le_infty _)
    exact (h.continuousAt.comp (f := (·, 0))
      (continuousAt_id.prodMk_nhds continuousAt_const)).continuousWithinAt
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hc
  refine ⟨max C 1, by positivity, fun z hz hz' x => (hC _ ?_).trans (le_max_left _ _)⟩
  refine ⟨⟨by simpa, hz⟩, ⟨by positivity, inv_le_one_of_one_le₀ (by simp)⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  simp

theorem absorb_gaussian (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → (1 + r) ^ n ≤ C * Real.exp (r ^ 2 / t) := by
  refine ⟨Real.exp (2 / t) * n.factorial * t ^ n, by positivity, fun r hr => ?_⟩
  have h := Real.pow_div_factorial_le_exp ((2 + r ^ 2) / t) (by positivity) n
  rw [div_pow, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity),
    add_div, Real.exp_add] at h
  calc
    _ ≤ (2 + r ^ 2) ^ n := pow_le_pow_left₀ (by positivity)
      (by linarith only [sq_nonneg (r - 1 / 2)]) _
    _ ≤ _ := h.trans_eq (by ring)

private theorem re_rad_le {A : ℝ} (hz : re z = 1) (hz' : ‖z‖ ≤ A) (x : V d) :
    re (rad x / (4 * z)) ≤ -‖x‖ ^ 2 / (4 * A ^ 2) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr (ne_of_re_pos (by rw [hz]; exact zero_lt_one))
  calc
    _ = -‖x‖ ^ 2 / (4 * ‖z‖ ^ 2) := by
      rw [rad, RCLike.div_re]
      simp [hz, RCLike.normSq_eq_def']
      ring
    _ ≤ _ := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      gcongr

private theorem normalized_bound (is : List (Fin d)) {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : 𝕜, re z = 1 → ‖z‖ ≤ A → ∀ x,
      ‖iteratedPartialDeriv is (gaussianKernel z) x‖ ≤ C * Real.exp (-‖x‖ ^ 2 / (5 * A ^ 2)) := by
  have hA' := zero_lt_one.trans_le hA
  obtain ⟨B, hB, hb⟩ := patch_bound (𝕜 := 𝕜) is A
  obtain ⟨D, hD, hd⟩ := absorb_gaussian is.length (by positivity : 0 < 20 * A ^ 2)
  refine ⟨D * B, by positivity, fun z hz hz' x => ?_⟩
  have h := congrArg norm (iteratedPartialDeriv_gaussianKernel_patch is z (1 + ‖x‖)⁻¹ x)
  rw [norm_smul, inv_pow, Real.norm_of_nonneg (by positivity), norm_smul, norm_exp,
    inv_mul_eq_iff_eq_mul₀ (by positivity)] at h
  rw [h]
  calc
    _ ≤ (D * Real.exp (‖x‖ ^ 2 / (20 * A ^ 2))) * (Real.exp (-‖x‖ ^ 2 / (4 * A ^ 2)) * B) :=
      mul_le_mul (hd _ (norm_nonneg _))
        (mul_le_mul (Real.exp_le_exp.mpr (re_rad_le hz hz' x)) (hb z hz hz' x)
          (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by
      rw [show -‖x‖ ^ 2 / (5 * A ^ 2) = ‖x‖ ^ 2 / (20 * A ^ 2) + -‖x‖ ^ 2 / (4 * A ^ 2) by ring,
        Real.exp_add]
      ring

theorem sector_sqrt_factor {A : ℝ} (hz : 0 < re z) (hs : z ∈ heatSector A) :
    ∃ w : 𝕜, re w = 1 ∧ ‖w‖ ≤ A ∧ (√(re z) : 𝕜) ^ 2 * w = z := by
  refine ⟨(re z)⁻¹ • z, ?_, ?_, ?_⟩
  · rw [RCLike.smul_re]
    simp [hz.ne']
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hz, mul_comm]
    exact hs.2
  · rw [← RCLike.ofReal_pow, Real.sq_sqrt hz.le, ← RCLike.real_smul_eq_coe_mul,
      smul_inv_smul₀ hz.ne']

theorem norm_iteratedPartialDeriv_gaussianKernel_le (is : List (Fin d)) {A : ℝ} (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {z : 𝕜}, 0 < re z → z ∈ heatSector A → ∀ x,
      ‖iteratedPartialDeriv is (gaussianKernel z) x‖ ≤ C * (√(re z) ^ (d + is.length))⁻¹ *
        Real.exp (-‖x‖ ^ 2 / (5 * A ^ 2 * re z)) := by
  obtain ⟨C, hC, h⟩ := normalized_bound (𝕜 := 𝕜) is hA
  refine ⟨C, hC, fun {z} hz hs x => ?_⟩
  obtain ⟨w, hw, hw', hwz⟩ := sector_sqrt_factor hz hs
  have hr := Real.sqrt_pos.mpr hz
  have he := iteratedPartialDeriv_gaussianKernel_smul is (z := w) (by rw [hw]; exact zero_lt_one)
    hr ((√(re z))⁻¹ • x)
  rw [hwz, smul_inv_smul₀ hr.ne'] at he
  rw [he, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm C, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (h w hw hw' _).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow, Real.sq_sqrt hz.le]
  congr 2
  ring

end HeatKernel.KernelOperators

namespace HeatKernel

export KernelOperators (gaussianKernel_real gaussianKernel_nonneg
  gaussianKernel_ofReal contDiff_gaussianKernel partialDeriv_gaussianKernel
  integral_gaussianKernel integrable_gaussianKernel iteratedPartialDeriv_gaussianKernel_smul
    hasDerivAt_iteratedPartialDeriv_gaussianKernel norm_iteratedPartialDeriv_gaussianKernel_le)

/-! ## Rescaling heat flows -/

open scoped FastNormed FastVector

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_rescale {r : ℝ} (hr : 0 < r) (f : V d → E) :
    (∫ y, f y) = ∫ y, r ^ d • f (r • y) := by
  rw [integral_smul, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hr.le)]
  have : Module.finrank ℝ (V d) = d := finrank_euclideanSpace_fin
  rw [this, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem heat_zoom {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (f : V d → E) (c x : V d) :
    heat (r ^ 2 * t) f (c + r • x) = heat t (fun y => f (c + r • y)) x := by
  rw [heat, ite_eq_right (by positivity), heat, ite_eq_right ht.ne',
    convolution_lsmul, convolution_lsmul, integral_rescale hr]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have eq : gaussianKernel (r ^ 2 * t) (r • y) = (r ^ d)⁻¹ * gaussianKernel t y := by
    exact KernelOperators.gaussianKernel_smul ht hr y
  simp [eq, smul_sub, smul_smul, hr.ne', ← add_sub_assoc]

end HeatKernel

end

end OAI.Analysis
