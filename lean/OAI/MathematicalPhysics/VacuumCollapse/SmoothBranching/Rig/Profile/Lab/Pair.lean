module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Profile.Lab.Screen
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# The incoming pulse seen in a screen

The multiplier construction in Mp1.1 (common linearized eikonal)
and the spectral formula for shear in Mp1.2. Rather than estimate
the apparent grazing singularity in the screen change itself,
we identify that change on TT tensors as a Householder reflection.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Profile.Lab

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

section
open SmoothBranching.Extensions

open EAlg _root_.Filter _root_.Set MeasureTheory
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise _root_.ContDiff Topology

sb_fix_matrix

/-- Evaluate a complex amplitude as a tensor on two real vectors. -/
def eval (v w : V 4) : Ten ℂ →L[ℂ] ℂ :=
  ∑ i, ∑ j, ((v i : ℂ) * w j) • ContinuousLinearMap.proj (ix i j)

lemma eval_apply (v w a) : eval v w a = ∑ i, ∑ j, (v i : ℂ) * w j * a (ix i j) := by
  simp [eval]

lemma eval_re (v w a) : (eval v w a).re = bil (mat (re a)) v w := by
  simp [eval_apply, bil, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, mul_comm (w j)]
  rfl

lemma eval_im (v w a) : (eval v w a).im = bil (mat (im a)) v w := by
  simp [eval_apply, bil, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, mul_comm (w j)]
  rfl

lemma eval_comm (v w a) : eval v w a = eval w v a := by
  apply Complex.ext
  · rw [eval_re, eval_re, bil_comm (isSymm_mat _)]
  · rw [eval_im, eval_im, bil_comm (isSymm_mat _)]

lemma eval_adjust (v w t x a) :
    eval v (w - t • x) a = eval v w a - (t:ℝ) * eval v x a := by
  apply Complex.ext <;> simp [eval_re, eval_im, bil_sub_right, bil_smul_right]

lemma norm_eval_le (v w a) :
    ‖eval v w a‖ ≤ 16 * rad v * rad w * ‖a‖ := by
  rw [eval_apply]
  have h i j : ‖(v i : ℂ) * w j * a (ix i j)‖ ≤ rad v * rad w * ‖a‖ := by
    simp only [norm_mul, Complex.norm_real]
    have hv := rad_nonneg v
    have hw := rad_nonneg w
    gcongr
    · exact (norm_le_pi_norm _ _).trans (norm_le_rad _)
    · exact (norm_le_pi_norm _ _).trans (norm_le_rad _)
    · exact norm_le_pi_norm _ _
  apply (norm_sum_le_of_le _ (fun i _ => norm_sum_le_of_le _ (fun j _ => h i j))).trans
  simp; exact le_of_eq (by ring)

variable {p : Profile} {O : Mat 3 3} {ξ : V 3}

lemma eval_null (hp : Good p) (ξ v) : eval v (L (dir ξ)) (p ξ) = 0 := by
  have b {h} (ht : Pulse.TT (dir ξ) h) : bil (mat h) v (L (dir ξ)) = 0 := by
    have e : L (dir ξ) = Pulse.e₀ + tx 0 (dir ξ) := by
      rw [Pulse.e₀, ← tx_add, add_zero, zero_add, L]
    rw [bil, e, Matrix.mulVec_add, ht.time, ht.normal, zero_add, dotProduct_zero]
  apply Complex.ext
  · rw [eval_re, b (hp.re ξ)]; rfl
  · rw [eval_im, b (hp.im ξ)]; rfl

lemma eval_gap (hp : Good p) (v n) (t : ℝ) (ξ) :
    eval v (n - t • L (dir ξ)) (p ξ) = eval v n (p ξ) := by
  rw [eval_adjust, eval_null hp, mul_zero, sub_zero]

def gap (O : Mat 3 3) (ξ : V 3) := normal O - dir ξ

lemma dot_gap (h : Ortho O) (hx : 0 < rad ξ) :
    gap O ξ ⬝ᵥ gap O ξ = 2 * (kappa O ξ / rad ξ) := by
  rw [gap, dot_sub_unit h.unit (rad_dir (rad_eq_zero.not.mp hx.ne')),
    dir, dotProduct_smul, smul_eq_mul, kappa]
  field_simp

lemma rad_zero_tx {n} (x : V n) : rad (tx 0 x) = rad x := by
  rw [rad, rad, Pulse.tx_dot, zero_mul, zero_add]

/-- Divide the forcing by the frequency tested on L. -/
def primitive (p : Profile) (O : Mat 3 3) (ξ : V 3) : ℂ :=
  eval (L (normal O)) (L (normal O)) (amp p ξ) / (Complex.I * kappa O ξ)

lemma bound_primitive (h : Ortho O) (hp : Good p) (hk : 0 < kappa O ξ) :
    ‖primitive p O ξ‖ ≤ 32 * (rad ξ)⁻¹ ^ 2 * ‖p ξ‖ := by
  let v := L (normal O)
  let u := v - (1 : ℝ) • L (dir ξ)
  have hx := rad_pos_of_kappa hk
  have r : rad u ^ 2 = 2 * (kappa O ξ / rad ξ) := by
    simp only [u, v, L, one_smul, ← tx_sub, sub_self, rad_zero_tx]
    exact (rad_sq _).trans (dot_gap h hx)
  have eq : eval u u (p ξ) = eval v v (p ξ) :=
    (eval_gap hp ..).trans ((eval_comm u v _).trans (eval_gap hp ..))
  rw [primitive, amp, map_smul, norm_div, norm_smul, norm_inv, norm_mul, Complex.norm_I,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hk.le,
      Real.norm_of_nonneg hx.le, ← eq, one_mul]
  calc
    _ ≤ (rad ξ)⁻¹ * (16 * rad u * rad u * ‖p ξ‖) / kappa O ξ := by
        gcongr; exact norm_eval_le ..
    _ = _ := by rw [mul_assoc 16, ← sq, r]; field_simp; ring

lemma primitive_moments (h : Ortho O) (hp : Good p) :
    Moments 1 freq (primitive p O) := by
  have a := (eval (L (normal O)) (L (normal O))).continuous
  have hm : AEMeasurable (primitive p O) :=
    (a.comp_aestronglyMeasurable (moments_wave hp).amp).aemeasurable.div
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_kappa O))).aemeasurable
  refine ⟨continuous_freq.aestronglyMeasurable, hm.aestronglyMeasurable, fun n _ => ?_⟩
  obtain ⟨B, hb, band⟩ := hp.band
  have hi : Integrable (fun ξ => ‖freq ξ‖ ^ n * (32 * B ^ 2 * ‖p ξ‖)) :=
    ((continuous_freq.norm.pow n).mul (continuous_const.mul hp.cd.continuous.norm))
      |>.integrable_of_hasCompactSupport hp.compactSupport.norm.mul_left.mul_left
  refine hi.mono' ((continuous_freq.norm.pow n).aestronglyMeasurable.mul
    hm.aestronglyMeasurable.norm) ?_
  filter_upwards [h.kappa_pos_ae] with ξ hk
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  apply (bound_primitive h hp hk).trans
  rcases eq_or_ne (p ξ) 0 with e | q
  · simp [e]
  have hx := rad_pos_of_kappa hk
  gcongr
  exact (inv_le_comm₀ hx hb).mpr (band ξ q).1

def psi (p : Profile) (O : Mat 3 3) (z) :=
  (osc 1 freq (primitive p O) z).re

lemma psi_cd (h : Ortho O) (hp : Good p) :
    ContDiff ℝ ∞ (psi p O) :=
  Complex.reCLM.contDiff.comp (primitive_moments h hp).cd

section

variable {X : Type*} [MeasureSpace X]

/-- A real value presented as the real part of an (absolutely
convergent) complex integral. -/
structure From (v : ℝ) (f : X → ℂ) : Prop where
  integrable : Integrable f
  value : v = (∫ x, f x).re

variable {a b : ℝ} {f g : X → ℂ}

lemma From.add (h : From a f) (k : From b g) : From (a + b) (fun x => f x + g x) :=
  ⟨h.integrable.add k.integrable, by
    rw [integral_add h.integrable k.integrable, h.value, k.value, Complex.add_re]⟩

lemma From.sub (h : From a f) (k : From b g) : From (a - b) (fun x => f x - g x) :=
  ⟨h.integrable.sub k.integrable, by
    rw [integral_sub h.integrable k.integrable, h.value, k.value, Complex.sub_re]⟩

lemma From.congr (h : From a f) (e : f =ᵐ[volume] g) : From a g :=
  ⟨h.integrable.congr e, by rw [← integral_congr_ae e, h.value]⟩

variable {d : ℕ} {k : X → V d}

lemma Moments.from_re (h : Moments 0 k f) (z) :
    From (osc 0 k f z).re (fun x => cis (k x ⬝ᵥ z) * f x) := by
  refine ⟨?_, ?_⟩
  · simpa only [sub_zero, smul_eq_mul] using h.integrable z
  · simp [osc]

lemma Moments.from_bil {F : X → Ten ℂ} (h : Moments 0 k F) (z v w) :
    From (bil (mat (both (osc 0 k F z))) v w / 2)
      (fun x => cis (k x ⬝ᵥ z) * eval v w (F x)) := by
  have hi := h.integrable z
  rw [show bil (mat (both (osc 0 k F z))) v w / 2 =
      (eval v w (osc 0 k F z)).re by
    rw [eval_re]
    change bil (mat ((2:ℝ) • re _)) _ _ / _ = _
    rw [map_smul, bil, bil, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring]
  rw [osc, ← (eval v w).integral_comp_comm hi]
  apply From.congr ⟨(eval v w).integrable_comp hi, rfl⟩
  simp only [sub_zero, map_smul, smul_eq_mul]
  exact .rfl

lemma Moments.fderiv_clm {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {c} {F : X → E}
    (h : Moments c k F) (A : E →L[ℝ] G) (z v) :
    fderiv ℝ (fun z => A (osc c k F z)) z v =
      A (osc 0 k (fun x => phase (k x) v • F x) z) := by
  have g := h.diff_osc z
  change fderiv ℝ (A ∘ osc c k F) z v = _
  rw [(A.hasFDerivAt.comp z g.1.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, g.2]

lemma Moments.from_second {c} (h : Moments c k f) (z v w) :
    From (fderiv ℝ (fderiv ℝ (fun z => (osc c k f z).re)) z v w)
      (fun x => cis (k x ⬝ᵥ z) * (phase (k x) v * (phase (k x) w * f x))) := by
  let A := Complex.reCLM
  let F y := A (osc c k f y)
  have hc : ContDiff ℝ 1 (fderiv ℝ F) :=
    (A.contDiff.comp h.cd).fderiv_right (by decide)
  have e : fderiv ℝ (fun y => fderiv ℝ F y w) z v =
      fderiv ℝ (fderiv ℝ F) z v w := by
    rw [fderiv_clm_apply ((hc.differentiable one_ne_zero) z) (differentiableAt_const w)]
    simp
  change From (fderiv ℝ (fderiv ℝ F) z v w) _
  rw [← e, show (fun y => fderiv ℝ F y w) = _ from funext fun y => h.fderiv_clm A y w,
      (h.mark w).fderiv_clm]
  exact ((h.mark w).mark v).from_re z

end

open Moments

lemma phase_L (O ξ) :
    phase (freq ξ) (L (normal O)) = Complex.I * kappa O ξ := by
  change Complex.I * ↑(freq ξ ⬝ᵥ L _) = _
  rw [freq_dot_L]

lemma psi_grad (h : Ortho O) (hp : Good p) (z v) :
    From (fderiv ℝ (psi p O) z v)
      (fun ξ => cis (freq ξ ⬝ᵥ z) * (phase (freq ξ) v * primitive p O ξ)) := by
  have hm := primitive_moments h hp
  change From (fderiv ℝ (fun z => Complex.reCLM (osc 1 freq _ z)) z v) _
  rw [hm.fderiv_clm]
  exact (hm.mark v).from_re _

lemma psi_transport (h : Ortho O) (hp : Good p) (z) :
    fderiv ℝ (psi p O) z (L (normal O)) =
      bil (mat (wave p z)) (L (normal O)) (L (normal O)) / 2 := by
  rw [wave_eq, ((moments_wave hp).from_bil ..).value]
  apply ((psi_grad h hp ..).congr _).value
  filter_upwards [h.kappa_pos_ae] with ξ hk
  rw [phase_L, primitive, mul_div_cancel₀]
  exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne')

private lemma char_cis (t : ℝ) :
    (Real.fourierChar (-((-(2*Real.pi)⁻¹) * t)) : ℂ) = cis t := by
  rw [Real.fourierChar_apply, neg_mul, neg_neg, mul_inv_cancel_left₀ (by positivity),
      mul_comm, cis]

lemma rl {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
    {l : Filter I} {w : I → X →L[ℝ] ℝ}
    (hw : Tendsto (fun i => ‖w i‖) l atTop) (f : X → ℂ) :
    Tendsto (fun i => ∫ x, cis (w i x) * f x) l (𝓝 0) := by
  let w' (i : I) : X →L[ℝ] ℝ := (-(2 * Real.pi)⁻¹) • w i
  have hw' : Tendsto w' l (cocompact _) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simp only [w', norm_smul, norm_neg]
    exact hw.const_mul_atTop (norm_pos_iff.mpr (by positivity))
  refine ((tendsto_integral_exp_smul_cocompact f volume).comp hw').congr
    (fun i => integral_congr_ae (.of_forall fun x => ?_))
  rw [Circle.smul_def]
  exact congrArg (· * f x) (char_cis _)

lemma Ortho.ray_decay (h : Ortho O) (a : V 3 → ℂ) :
    Tendsto (fun t => ∫ ξ, cis (t * kappa O ξ) * a ξ) atTop (𝓝 0) := by
  let g (p : ℝ × V 2) : ℂ := if 0 < p.1 then
    (rad (mode O p.1 p.2) / p.1) • a (mode O p.1 p.2)
    else 0
  let w (t : ℝ) : ℝ × V 2 →L[ℝ] ℝ := t • ContinuousLinearMap.fst ℝ _ _
  have hw : Tendsto (fun t => ‖w t‖) atTop atTop := by
    refine tendsto_atTop_mono (fun t => (le_abs_self t).trans ?_) tendsto_id
    simpa [w] using (w t).le_opNorm (1, 0)
  have : (volume : Measure (ℝ × V 2)).IsAddHaarMeasure :=
    inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure (V 2))).IsAddHaarMeasure)
  refine (rl hw g).congr fun t => Eq.symm (h.transfer ?_ ?_).2
  · intro k y hk
    simp [g, hk.not_gt]
  · intro ξ hk
    change _ = _ • (cis (t * kappa O ξ) * g _)
    simp only [g, hk, ite_true, h.mode_kappa hk]
    rw [mul_smul_comm, smul_smul, div_mul_div_cancel₀ (rad_pos_of_kappa hk).ne',
        div_self hk.ne', one_smul]

lemma tends_form {I : Type*} {l : Filter I} {d} {f : I → V d →L[ℝ] ℝ}
    (hf : ∀ v, Tendsto (fun i => f i v) l (𝓝 0)) :
    Tendsto f l (𝓝 0) := by
  let P (j : Fin d) : V d →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have h : Tendsto (fun i => ∑ j, f i (Pi.single j 1) • P j) l (𝓝 (∑ j, (0:ℝ) • P j)) :=

    tendsto_finsetSum _ fun _ _ => (hf _).smul tendsto_const_nhds
  simp only [zero_smul, Finset.sum_const_zero] at h
  refine h.congr fun i => ContinuousLinearMap.ext fun v => ?_
  conv_rhs => rw [← sum_smul_single_one v]
  simp [P, mul_comm]

lemma linear_phase (h : Ortho O) (hp : Good p) :
    LinearPhase p (normal O) (psi p O) where
  cd := contDiff_infty.mp (psi_cd h hp) 2
  origin := by simp [psi, osc, cis_zero]
  transport := psi_transport h hp
  decay z := by
    apply tends_form
    intro v
    let a (ξ) := cis (freq ξ ⬝ᵥ z) * (phase (freq ξ) v * primitive p O ξ)
    apply (Complex.continuous_re.tendsto 0 |>.comp (h.ray_decay a)).congr
    intro t
    rw [(psi_grad h hp ..).value]
    simp only [Function.comp_apply, a, dotProduct_add, dotProduct_smul, smul_eq_mul, freq_dot_L]
    simp_rw [add_comm _ (t * _), cis_add, mul_assoc]

/-! ## Spectral shear -/

lemma bil_shear (p n ψ z v w) :
    let d := mat.comp (fderiv ℝ (wave p) z)
    bil (shear p n ψ z) v w = bil (hessian ψ z) v w +
      (bil (d (L n)) v w / 2 - bil (d v) w (L n) / 2 - bil (d w) v (L n) / 2) := by
  intro d
  let D : V 4 →ₗ[ℝ] V 4 := {
    toFun := fun v => d v *ᵥ L n
    map_add' := by simp [Matrix.add_mulVec]
    map_smul' := by simp [Matrix.smul_mulVec] }
  let A := LinearMap.toMatrix' D
  have eq : shear p n ψ z = hessian ψ z + (2 : ℝ)⁻¹ • (d (L n) - Aᵀ - A) := by
    ext i j
    simp only [A, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.transpose_apply, LinearMap.toMatrix'_apply, shear, Matrix.of_apply]
    rw [div_eq_inv_mul]; rfl
  have et : v ⬝ᵥ Aᵀ *ᵥ w = w ⬝ᵥ A *ᵥ v := bil_transpose ..
  have act (x) : A *ᵥ x = d x *ᵥ L n := D.toMatrix'_mulVec x
  rw [eq]
  unfold bil
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
    Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub, et, act, act, smul_eq_mul]
  ring

def shift (O : Mat 3 3) (ξ v) := (freq ξ ⬝ᵥ v) / kappa O ξ

def test (O : Mat 3 3) (ξ v) := v - shift O ξ v • L (normal O)

lemma eval_test (O ξ v w a) :
    let l := L (normal O)
    let t := shift O ξ
    eval (test O ξ v) (test O ξ w) a =
      eval v w a - t v * eval w l a - t w * (eval v l a - t v * eval l l a) := by
  intro l t
  unfold test
  rw [eval_adjust, eval_comm _ w, eval_adjust, eval_comm (_ - _) (L _), eval_adjust]
  rw [eval_comm w v, eval_comm (L _) v]

lemma from_wave (hp : Good p) (z x v w) :
    From (bil (mat (fderiv ℝ (wave p) z x)) v w / 2)
      (fun ξ => cis (freq ξ ⬝ᵥ z) * (phase (freq ξ) x * eval v w (amp p ξ))) := by
  have h := moments_wave hp
  rw [wave_eq, h.fderiv_clm]
  simpa only [map_smul, smul_eq_mul] using (h.mark x).from_bil z v w

theorem shear_spectrum (h : Ortho O) (hp : Good p) (z v w) :
    From (bil (shear p (normal O) (psi p O) z) v w)
      (fun ξ => cis (freq ξ ⬝ᵥ z) * (Complex.I * kappa O ξ *
        eval (test O ξ v) (test O ξ w) (amp p ξ))) := by
  rw [bil_shear, bil_hessian (linear_phase h hp).cd]
  refine (((primitive_moments h hp).from_second z v w).add
    (((from_wave hp z _ v w).sub (from_wave hp z v w _)).sub (from_wave hp z w v _))).congr ?_
  filter_upwards [h.kappa_pos_ae] with ξ hk
  let t := shift O ξ
  let l := L (normal O)
  let c := Complex.I * kappa O ξ
  have eq (x) : phase (freq ξ) x = (t x:ℂ) * c := by
    change Complex.I * ↑(freq ξ ⬝ᵥ x) =
      ↑((freq ξ ⬝ᵥ x) / kappa O ξ) * (Complex.I * kappa O ξ)
    push_cast
    field_simp [hk.ne']
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne')
  have eq' : phase (freq ξ) w * primitive p O ξ =
      t w * eval l l (amp p ξ) := by
    rw [eq, mul_assoc, primitive, mul_div_cancel₀ _ hc]
  rw [eval_test, eq', eq v, phase_L, eq w]
  dsimp only [l, t, c]
  ring

lemma energy_eq (h : Ortho O) (hp : Good p) (z) :
    energy p (normal O) (psi p O) z =
      ∑ i, ∑ j, bil (shear p (normal O) (psi p O) z) (across O i) (across O j) ^ 2 := by
  refine h.square_trace ?_ ?_
  · ext i j
    rw [Matrix.transpose_apply, ← bil_single (shear _ _ _ _), ← bil_single (shear _ _ _ _),
      (shear_spectrum h hp ..).value, (shear_spectrum h hp ..).value]
    apply congrArg Complex.re
    exact integral_congr_ae (.of_forall fun _ => by beta_reduce; rw [eval_comm])
  · funext i
    rw [Pi.zero_apply, ← one_mul ((_ *ᵥ _) _), ← single_dotProduct, ← bil,
      (shear_spectrum h hp ..).value]
    apply (congrArg Complex.re (integral_congr_ae (g := fun _ => 0) ?_)).trans
    · simp
    filter_upwards [h.kappa_pos_ae] with ξ hk
    have eq : test O ξ (L (normal O)) = 0 := by
      rw [test, shift, freq_dot_L, div_self hk.ne', one_smul, sub_self]
    rw [eq, eval_apply]
    simp

/-! ## Spectral amplitudes in the turned screen -/

/-- Householder-reflected frame with first column in propagation direction. -/
def turnTo (O : Mat 3 3) (ξ : V 3) := house (gap O ξ) * O

lemma Ortho.gap_ne (h : Ortho O) (hk : 0 < kappa O ξ) : gap O ξ ≠ 0 := by
  have hx := rad_pos_of_kappa hk
  have hp : 0 < gap O ξ ⬝ᵥ gap O ξ := by rw [dot_gap h hx]; positivity
  exact fun e => by simp [e] at hp

lemma Ortho.turn (h : Ortho O) (hk : 0 < kappa O ξ) : Ortho (turnTo O ξ) :=
  (ortho_house (h.gap_ne hk)).mul h

lemma Ortho.normal_turn (h : Ortho O) (hk : 0 < kappa O ξ) :
    normal (turnTo O ξ) = dir ξ := by
  have hd := rad_dir (rad_pos_iff.mp (rad_pos_of_kappa hk))
  rw [normal, turnTo, ← Matrix.mulVec_mulVec]
  exact house_sub h.unit hd (sub_ne_zero.mp (h.gap_ne hk))

lemma Ortho.rad_across (h : Ortho O) (i) : rad (across O i) = 1 := by
  rw [across, basisVec, rad_zero_tx, h.rad_act]
  simp [rad_eq_one]

lemma Ortho.across_turn (h : Ortho O) (hk : 0 < kappa O ξ) (i) :
    test O ξ (across O i) =
      across (turnTo O ξ) i - shift O ξ (across O i) • L (dir ξ) := by
  let v := O *ᵥ Pi.single i.succ 1
  have e : normal O ⬝ᵥ v = 0 := by
    simp only [normal, v, h.dot, dotProduct_single]; simp [axis]

  have hx := rad_pos_of_kappa hk
  let t := shift O ξ (across O i)
  have eq : house (gap O ξ) *ᵥ v = v - t • gap O ξ := by
    rw [house_act, dot_gap h hx]
    congr 2
    change _ = (tx (rad ξ) (-ξ) ⬝ᵥ tx 0 v) / _
    rw [Pulse.tx_dot, mul_zero, zero_add, gap, dir, sub_dotProduct, e, smul_dotProduct,
      smul_eq_mul, zero_sub, neg_dotProduct]
    field_simp
  change tx 0 v - t • tx 1 (normal O) =
    tx 0 (turnTo O ξ *ᵥ _) - t • tx 1 (dir ξ)
  rw [turnTo, ← Matrix.mulVec_mulVec, eq, ← tx_smul, ← tx_smul, ← tx_sub, ← tx_sub,
    gap, smul_sub, sub_sub, sub_add_cancel]

/-- TT amplitude between transverse columns. In light front coordinates,
extended by zero. -/
def screen (p : Profile) (O : Mat 3 3) (i j : Fin 2) (k : ℝ) (y : V 2) : ℂ :=
  if 0 < k then
    let ξ := mode O k y
    eval (across (turnTo O ξ) i) (across (turnTo O ξ) j) (p ξ)
  else 0

lemma screen_off {k} (hk : k ≤ 0) (p O i j y) : screen p O i j k y = 0 :=
  ite_eq_right hk.not_gt

lemma screen_eval (h : Ortho O) (hp : Good p) (hk : 0 < kappa O ξ) (i j) :
    screen p O i j (kappa O ξ) (perp O ξ) =
      eval (test O ξ (across O i)) (test O ξ (across O j)) (p ξ) := by
  simp only [screen, hk, ite_true, h.mode_kappa hk, h.across_turn hk]
  rw [eval_gap hp, eval_comm (_ - _), eval_gap hp, eval_comm]

lemma norm_screen (h : Ortho O) (p i j k y) :
    ‖screen p O i j k y‖ ≤ 16 * ‖p (mode O k y)‖ := by
  rcases le_or_gt k 0 with hk | hk
  · rw [screen_off hk, norm_zero]; positivity
  have ht := h.turn (ξ := mode O k y) (by rwa [h.kappa_mode hk])
  simp only [screen, hk, ite_true]
  exact (norm_eval_le ..).trans (by rw [ht.rad_across, ht.rad_across, mul_one, mul_one])

lemma screen_support {i j k y} (hs : screen p O i j k y ≠ 0) :
    0 < k ∧ p (mode O k y) ≠ 0 := by
  unfold screen at hs
  split at hs
  · exact ⟨‹_›, fun e => hs (by simp [e])⟩
  · exact (hs rfl).elim

def wavefront (k : ℝ) (y : V 2) (x : V 3) :=
  cis (tx (slow k y) y ⬝ᵥ x)

def along (O : Mat 3 3) (z : V 4) : ℝ :=
  (z 0 + normal O ⬝ᵥ sp z) / 2

lemma Ortho.along_shift (h : Ortho O) (z) (t : ℝ) :
    along O (z + t • L (normal O)) = along O z + t := by
  simp only [along, L, Pi.add_apply, Pi.smul_apply, tx_zero, sp_add, sp_smul, sp_tx,
    dotProduct_add, dotProduct_smul, rad_eq_one.mp h.unit, smul_eq_mul]
  ring

lemma From.transfer (h : Ortho O) {v} {f : V 3 → ℂ} (hf : From v f)
    {g : ℝ × V 2 → ℂ}
    (hg : ∀ k y, k ≤ 0 → g (k, y) = 0)
    (he : ∀ ξ, 0 < kappa O ξ → f ξ = (kappa O ξ / rad ξ) • g (kappa O ξ, perp O ξ)) :
    From v g :=
  let l := h.transfer hg he
  ⟨l.1.mp hf.integrable, by rw [hf.value, l.2]⟩

lemma shear_screen (h : Ortho O) (hp : Good p) (z i j) :
    From (bil (shear p (normal O) (psi p O) z) (across O i) (across O j))
      (fun q : ℝ × V 2 => cis (along O z * q.1) *
        (Complex.I * (wavefront q.1 q.2 (project O z) * screen p O i j q.1 q.2))) := by
  refine (shear_spectrum h hp ..).transfer h (fun _ _ hk => by simp [screen_off hk]) ?_
  intro ξ hk
  have e := h.freq_mode hk (perp O ξ) z
  rw [h.mode_kappa hk] at e
  rw [screen_eval h hp hk, amp, map_smul, e, cis_add, wavefront, along, mul_comm _ (kappa O ξ),
    smul_eq_mul, Complex.real_smul, Complex.ofReal_div]
  ring

lemma continuous_across (i) : Continuous (fun O => across O i) :=
  continuous_const.tx (continuous_id.matrix_mulVec continuous_const)

lemma tendsto_screen {X : Type*} {l : Filter X} {P : X → Profile}
    {A : X → Mat 3 3} {K : X → ℝ} {Y : X → V 2} {k y}
    (h : Ortho O) (hp : ∀ Z ξ, Tendsto Z l (𝓝 ξ) →
      Tendsto (fun x => P x (Z x)) l (𝓝 (p ξ))) (ha : Tendsto A l (𝓝 O))
    (hk : 0 < k) (ht : Tendsto K l (𝓝 k)) (hy : Tendsto Y l (𝓝 y)) (i j) :
    Tendsto (fun x => screen (P x) (A x) i j (K x) (Y x)) l (𝓝 (screen p O i j k y)) := by
  let M (x) := mode (A x) (K x) (Y x)
  have hs : Tendsto (fun x => slow (K x) (Y x)) l (𝓝 (slow k y)) :=
    (((continuous_rad.tendsto y).comp hy).pow 2).div (tendsto_const_nhds.mul ht) (by positivity)
  have hm : Tendsto M l (𝓝 (mode O k y)) := by
    apply ha.matrix_mulVec
    apply tendsto_pi_nhds.mpr
    refine Fin.cases (hs.sub (ht.div_const 2)) (fun i => ?_)
    exact tendsto_pi_nhds.mp hy.neg i
  have hm' : 0 < kappa O (mode O k y) := by rwa [h.kappa_mode hk]
  have hd := (contDiffAt_dir (k := ∞)
    (rad_pos_iff.mp (rad_pos_of_kappa hm'))).continuousAt
  have hu : Tendsto (fun x => turnTo (A x) (M x)) l (𝓝 (turnTo O (mode O k y))) :=
    ((cd_house (h.gap_ne hm')).continuousAt.tendsto.comp
      (((continuous_normal.tendsto _).comp ha).sub (hd.tendsto.comp hm))).mul ha

  rw [screen, ite_eq_left hk]
  suffices Tendsto (fun x => eval (across (turnTo (A x) (M x)) i)
      (across (turnTo (A x) (M x)) j) (P x (M x))) l
      (𝓝 (eval (across (turnTo O (mode O k y)) i)
        (across (turnTo O (mode O k y)) j) (p (mode O k y)))) by
    apply this.congr'
    filter_upwards [ht.eventually (lt_mem_nhds hk)] with x hx
    rw [screen, ite_eq_left hx]
  simp only [eval_apply]
  have hg i m := (tendsto_pi_nhds.mp (((continuous_across i).tendsto _).comp hu) m).ofReal
  exact tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ =>
    ((hg _ _).mul (hg _ _)).mul (tendsto_pi_nhds.mp (hp _ _ hm) _)

lemma measurable_screen (h : Ortho O) (hp : Good p) (i j) :
    Measurable (Function.uncurry (screen p O i j)) := by
  let S : Set (ℝ × V 2) := {z | 0 < z.1}
  have h1 : ContinuousOn (Function.uncurry (screen p O i j)) S := by
    intro z hz
    exact (tendsto_screen h (fun _ ξ he => (hp.cd.continuous.tendsto ξ).comp he)
      tendsto_const_nhds hz (continuous_fst.tendsto z) (continuous_snd.tendsto z) i j).mono_left nhdsWithin_le_nhds
  have h2 : ContinuousOn (Function.uncurry (screen p O i j)) Sᶜ :=
    (continuousOn_const (c := 0)).congr fun _ hz => screen_off (le_of_not_gt hz) ..
  classical
  simpa using h1.measurable_piecewise h2 (measurableSet_lt measurable_const measurable_fst)

/-! ## Plancherel on the ray -/

open FourierTransform
open scoped ComplexConjugate SchwartzMap TemperedDistribution Real

private lemma pl_real {g : ℝ → ℂ} (hg : Integrable g) (hg' : MemLp g 2) :
    Integrable (fun t => ‖𝓕 g t‖^2) ∧
      ∫ t, ‖𝓕 g t‖^2 = ∫ t, ‖g t‖^2 := by
  let G := hg'.toLp g
  have hc : Continuous (𝓕 g) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hg
  have h : (fun x => 𝓕 G x) =ᵐ[volume] 𝓕 g := by
    refine ae_eq_of_integral_contDiff_smul_eq
      ((Lp.memLp _).locallyIntegrable (by norm_num)) hc.locallyIntegrable ?_
    intro f hd hs
    have hs' := hs.comp_left Complex.ofReal_zero
    let φ := hs'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hd)
    simp only [← Complex.coe_smul]
    change ∫ x, φ x • _ = ∫ x, φ x • _
    rw [← Lp.toTemperedDistribution_apply, ← Lp.fourier_toTemperedDistribution_eq,
      TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    trans ∫ x, 𝓕 φ x • g x
    · exact integral_congr_ae (EventuallyEq.refl _ _ |>.smul hg'.coeFn_toLp)
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner φ.integrable hg
  refine ⟨((Lp.memLp _).ae_eq h).integrable_norm_pow (by norm_num), ?_⟩
  have e := congrArg Complex.re (Lp.inner_fourier_eq G G)
  rw [L2.inner_def, L2.inner_def] at e
  simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow, integral_complex_ofReal,
    Complex.ofReal_re] at e
  refine (integral_congr_ae ?_).trans (e.trans (integral_congr_ae ?_))
  · filter_upwards [h] with x hx using congrArg (fun z => ‖z‖ ^ 2) hx.symm
  · filter_upwards [hg'.coeFn_toLp] with x hx using congrArg (fun z => ‖z‖ ^ 2) hx

lemma int_mod {g : ℝ → ℂ} (hg : Integrable g) (t) :
    Integrable (fun k => cis (t * k) * g k) := by
  apply hg.mono (((continuous_cis.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
    hg.aestronglyMeasurable)
  exact .of_forall fun k => by simp [norm_cis]

lemma pl_half {F : ℝ → ℝ} {g : ℝ → ℂ}
    (hg : Integrable g) (hg' : MemLp g 2) (hs : ∀ t ≤ 0, g t = 0) (a : ℝ)
    (he : ∀ t, F t = (∫ k, cis ((a+t) * k) * g k).re) :
    Integrable (fun t => (F t)^2) ∧
      (∫ t, (F t)^2) = π * ∫ t, ‖g t‖^2 := by
  let h k := conj (g (-k))
  let c := -(2*π)⁻¹
  have hc : c ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hi : Integrable h := memLp_one_iff_integrable.mp (memLp_one_iff_integrable.mpr hg.comp_neg).star
  have hi' : MemLp h 2 := (hg'.comp_measurePreserving (Measure.measurePreserving_neg _)).star
  have ee (t) : 𝓕 (g + h) (c * (a+t)) = 2 * (F t : ℂ) := by
    have m (k) : Complex.exp (((-2*π*k*(c*(a+t)) : ℝ):ℂ) * Complex.I) = cis ((a+t)*k) := by
      rw [cis, mul_comm Complex.I]
      congr 3
      dsimp [c]
      field_simp
    simp only [Real.fourier_real_eq_integral_exp_smul, m, smul_eq_mul, Pi.add_apply, mul_add (_:ℂ)]
    rw [integral_add (int_mod hg _) (int_mod hi _), he,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.add_conj]
    congr 1
    rw [← integral_conj, ← integral_neg_eq_self]
    apply integral_congr_ae (.of_forall ?_)
    intro k
    simp [h, cis, ← Complex.exp_conj]
  let N t := ‖𝓕 (g + h) t‖^2
  obtain ⟨hN, hE⟩ := pl_real (hg.add hi) (hg'.add hi')
  have en : (fun t => (F t)^2) = fun t => N (c * (a+t)) / 4 := by
    funext t
    simp [N, ee, mul_pow]
    ring
  rw [en]
  refine ⟨(((hN.comp_mul_left' hc).comp_add_left a).div_const _), ?_⟩
  have cn : |c⁻¹| = 2*π := by simp only [c, inv_neg, inv_inv, abs_neg, abs_of_pos (by positivity : 0 < 2*π)]
  rw [integral_div, integral_add_left_eq_self (fun y => N (c * y)), Measure.integral_comp_mul_left,
    cn, show ∫ t, N t = _ from hE]
  have nn k : ‖(g+h) k‖^2 = ‖g k‖^2 + ‖g (-k)‖^2 := by
    rcases le_total k 0 with hk|hk
    · simp [h, hs k hk]
    · simp [h, hs (-k) (by linarith)]
  have ig := hg'.integrable_norm_pow (p := 2) (by decide)
  simp_rw [nn]
  rw [integral_add ig ig.comp_neg, integral_neg_eq_self (fun k => ‖g k‖^2), smul_eq_mul]
  ring

abbrev Sheet := ℝ → V 2 → ℂ
def line (b : Sheet) (x : V 3) (k : ℝ) :=
  ∫ y, wavefront k y x * b k y
def radiation (b : Sheet) (x : V 3) :=
  π * ∫ k, ‖line b x k‖^2

lemma norm_wavefront (k y x) : ‖wavefront k y x‖ = 1 := norm_cis _

lemma rad_le_shell {k} (hk : 0 < k) (y) : rad y ≤ slow k y + k/2 := by
  rw [slow]
  field_simp
  nlinarith [sq_nonneg (rad y-k)]

lemma line_bounded (h : Ortho O) (hp : Good p) (i j x) :
    ∃ C, ∀ k, ‖line (screen p O i j) x k‖ ≤ C := by
  obtain ⟨B, _, hb⟩ := hp.band
  obtain ⟨A, ha⟩ := hp.cd.continuous.bounded_above_of_compact_support hp.compactSupport
  let f := {y : V 2 | rad y ≤ B}.indicator (fun _ => 16*A)
  have hi : Integrable f :=
    (integrableOn_const (isCompact_rad_le B).measure_lt_top.ne).integrable_indicator
      (isCompact_rad_le B).measurableSet
  refine ⟨_, fun k => norm_integral_le_of_norm_le hi (.of_forall fun y => ?_)⟩
  rw [norm_mul, norm_wavefront, one_mul]
  by_cases he : rad y ≤ B
  · simpa [f, he] using
      (norm_screen h p i j k y).trans (mul_le_mul_of_nonneg_left (ha _) (by norm_num))
  · have ez : screen p O i j k y = 0 := by
      by_contra hn
      have ⟨hk, hn'⟩ := screen_support hn
      exact he ((rad_le_shell hk y).trans (by rw [← h.rad_mode hk]; exact (hb _ hn').2))
    simp [ez, f, he]

lemma shear_pl (h : Ortho O) (hp : Good p) (z i j) :
    let F := fun t : ℝ => bil (shear p (normal O) (psi p O)
      (z + t • L (normal O))) (across O i) (across O j)
    Integrable (fun t => F t ^ 2) ∧
      (∫ t, F t ^ 2) = radiation (screen p O i j) (project O z) := by
  intro F
  let g k := Complex.I * line (screen p O i j) (project O z) k
  let a := along O z
  have hF (t) : From (F t) (fun k => cis ((a+t)*k) * g k) := by
    have hh := shear_screen h hp (z + t • L (normal O)) i j
    simp only [h.along_shift, map_add, map_smul, h.project_L, smul_zero, add_zero] at hh
    unfold g line
    simp only [← integral_const_mul]
    exact ⟨hh.integrable.integral_prod_left, hh.value.trans
      (congrArg _ (integral_prod _ hh.integrable))⟩
  have hi : Integrable g := by simpa [cis] using (hF (-a)).integrable
  have hg k : ‖g k‖ = ‖line (screen p O i j) (project O z) k‖ := by simp [g]
  unfold radiation
  simp_rw [← hg]
  refine pl_half hi ?_ (fun t ht => by simp [g, line, screen_off ht]) a (fun t => (hF t).value)
  obtain ⟨C, hc⟩ := line_bounded h hp i j (project O z)
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  apply (hi.norm.const_mul C).mono' (hi.norm.aestronglyMeasurable.pow 2)
  exact .of_forall fun k => by
    rw [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), sq, hg]
    exact mul_le_mul_of_nonneg_right (hc k) (norm_nonneg _)

theorem energy_line (h : Ortho O) (hp : Good p) (z) :
    (∫ t : ℝ, energy p (normal O) (psi p O) (z + t • L (normal O))) =
      ∑ i, ∑ j, radiation (screen p O i j) (project O z) := by
  simp_rw [energy_eq h hp, ← (shear_pl h hp z _ _).2]
  rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ (fun _ _ => (shear_pl h hp z _ _).1))]
  exact Finset.sum_congr rfl fun i _ =>
    integral_finsetSum _ (fun _ _ => (shear_pl h hp z _ _).1)

end

/-!
# The paired-frequency Green formula

We solve the screen Poisson equation by pairing frequencies as in
Mp1. The subtraction at zero handles the would-be logarithmic
singularity. In addition to the natural dispersion law `k⁻¹`, we
allow a general `r k` (useful for changing variables in Mp3).

Here we prove the general smoothness/decay theory assuming moment
bounds, with a Riemann-Lebesgue argument directly in paired frequencies.
-/

section

open EAlg Filter Set MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise ContDiff Topology

sb_fix_matrix

open scoped ComplexConjugate Real

abbrev Pair := V 2 × V 2
abbrev Trio := ℝ × Pair

/-- `Ω` at unit dispersion: difference of half squared radii. -/
def beat (v : Pair) : ℝ := (rad v.2^2 - rad (v.2 - v.1)^2) / 2

def pitch (r : ℝ → ℝ) (v : Trio) : V 3 :=
  tx (r v.1 * beat v.2) v.2.1

lemma beat_eq (ζ y) : beat (ζ, y) = ζ ⬝ᵥ y - ζ ⬝ᵥ ζ / 2 := by
  simp only [beat, rad_sq, sub_dotProduct, dotProduct_sub, dotProduct_comm y ζ]
  ring

lemma continuous_beat : Continuous beat :=
  (((continuous_rad.comp continuous_snd).pow 2).sub
    ((continuous_rad.comp (continuous_snd.sub continuous_fst)).pow 2)).div_const _

def product (b : Sheet) (v : Trio) :=
  b v.1 v.2.2 * conj (b v.1 (v.2.2 - v.2.1))

def density (b : Sheet) (v : Trio) : ℂ :=
  product b v / rad v.2.1 ^ 2

/-- Green potential (per screen field; π not included). -/
def green (r : ℝ → ℝ) (b : Sheet) (x : V 3) :=
  (osc 1 (pitch r) (density b) x).re

abbrev Valid (r : ℝ → ℝ) (b : Sheet) :=
  Moments 1 (pitch r) (density b)

variable {r : ℝ → ℝ} {b : Sheet}

lemma green_origin (r b) : green r b 0 = 0 := by simp [green, osc, cis_zero]

lemma Valid.smooth (h : Valid r b) : ContDiff ℝ ∞ (green r b) :=
  Complex.reCLM.contDiff.comp h.cd

lemma Valid.pds (h : Valid r b) {l : List (Fin 3)} (hl : l ≠ []) (x) :
    From (SmoothBranching.pds l (green r b) x) (fun v =>
      cis (pitch r v ⬝ᵥ x) * (symbol l (pitch r v) * density b v)) := by
  rw [show green r b = fun x => Complex.reCLM (osc 1 (pitch r) (density b) x) from rfl,
    pds_clm_comp (l := l) Complex.reCLM (contDiff_infty.mp h.cd _).contDiffAt,
    h.pds_osc]
  simp only [hl, ite_false, sub_zero, smul_eq_mul, mul_assoc]
  exact ⟨by simpa [term, hl, mul_assoc] using h.integrable_term l x, rfl⟩

lemma ae_gap : ∀ᵐ v : Trio, v.2.1 ≠ 0 :=
  (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae (Measure.ae_ne _ _)

lemma lap_from (h : Valid r b) (x) :
    From (transverse (green r b) x) (fun v => -(cis (pitch r v ⬝ᵥ x) * product b v)) := by
  rw [transverse, Fin.sum_univ_two]
  refine ((h.pds (l := [1, 1]) (by decide) x).add (h.pds (l := [2, 2]) (by decide) x)).congr ?_
  filter_upwards [ae_gap] with v hv
  have hζ := Complex.ofReal_ne_zero.mpr (rad_eq_zero.not.mpr hv)
  simp only [symbol, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    ← sq, mul_pow, Complex.I_sq, ← mul_add, ← add_mul, density]
  rw [show pitch r v 1 = v.2.1 0 from rfl, show pitch r v 2 = v.2.1 1 from rfl,
    show (↑(v.2.1 0):ℂ)^2 + ↑(v.2.1 1)^2 = ↑(rad v.2.1)^2 by
      norm_cast; simp [rad_sq, dotProduct, Fin.sum_univ_two, ← sq]]
  field_simp

lemma cis_sub (a b) : cis (a-b) = cis a * conj (cis b) := by
  rw [sub_eq_add_neg, cis_add]; simp [cis, ← Complex.exp_conj]

lemma norm_square_pair (g : V 2 → ℂ)
    (hi : Integrable (fun v : Pair => -(g v.2 * conj (g (v.2 - v.1))))) :
    (∫ v : Pair, -(g v.2 * conj (g (v.2 - v.1)))) =
      -((‖∫ y, g y‖^2 : ℝ) : ℂ) := by
  refine (integral_prod_symm _ hi).trans ?_
  simp only [integral_neg, integral_const_mul, integral_conj, integral_sub_left_eq_self]
  rw [integral_mul_const, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma Valid.poisson (h : Valid r b) (x) :
    -transverse (green r b) x = ∫ k,
      ‖∫ y, cis (tx (r k * (rad y^2/2)) y ⬝ᵥ x) * b k y‖^2 := by
  let g k y := cis (tx (r k * (rad y^2/2)) y ⬝ᵥ x) * b k y
  let f (v : Trio) := -(g v.1 v.2.2 * conj (g v.1 (v.2.2 - v.2.1)))
  have t : From (transverse (green r b) x) f := by
    refine (lap_from h x).congr (.of_forall ?_)
    intro v
    have e : pitch r v = tx (r v.1 * (rad v.2.2^2/2)) v.2.2 -
        tx (r v.1 * (rad (v.2.2-v.2.1)^2/2)) (v.2.2-v.2.1) := by
      rw [pitch, beat, sub_div, mul_sub, ← tx_sub, sub_sub_cancel]
    simp only [product, f, g, e, sub_dotProduct, cis_sub, map_mul]
    ring
  have ae : (fun k => ∫ v, f (k, v)) =ᵐ[volume] (fun k => -((‖∫ y, g k y‖^2 : ℝ) : ℂ)) :=
    t.integrable.prod_right_ae.mono fun k hi => norm_square_pair (g k) hi
  rw [t.value, show ∫ x, f x = _ from integral_prod _ t.integrable, integral_congr_ae ae, integral_neg,
    integral_complex_ofReal, Complex.neg_re, Complex.ofReal_re, neg_neg]

lemma Valid.radiation (h : Valid (·⁻¹) b) (x) :
    π * -transverse (green (·⁻¹) b) x = radiation b x := by
  have s k y : k⁻¹ * (rad y^2/2) = slow k y := by rw [slow]; ring
  simp_rw [h.poisson, s]
  rfl

/-! ## Oscillatory decay

Two DCT lemmas let us prove vanishing by working along fibers,
and by freezing L¹ amplitudes.
-/

section Decay

variable {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
variable {X Y : Type*} [MeasureSpace X] [MeasureSpace Y]

def modulate (p : X → ℝ) (f : X → ℂ) (x) := cis (p x) * f x

omit [MeasureSpace X] in
lemma norm_modulate (p : X → ℝ) (f) (x) : ‖modulate p f x‖ = ‖f x‖ := by
  rw [modulate, norm_mul, norm_cis, one_mul]

lemma int_modulate {p : X → ℝ} {f : X → ℂ} (hp : AEStronglyMeasurable p)
    (hf : Integrable f) : Integrable (modulate p f) :=
  hf.mono ((continuous_cis.comp_aestronglyMeasurable hp).mul hf.aestronglyMeasurable)
    (.of_forall fun _ => (norm_modulate ..).le)

lemma vanish_fibers [SFinite (volume : Measure X)] [SFinite (volume : Measure Y)]
    {f : X × Y → ℂ} (hf : Integrable f)
    {p : I → X × Y → ℝ} (hp : ∀ᶠ i in l, AEStronglyMeasurable (p i))
    (h : ∀ᵐ x, Integrable (fun y => f (x, y)) →
      Tendsto (fun i => ∫ y, modulate (p i) f (x, y)) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, modulate (p i) f x) l (𝓝 0) := by
  suffices ht : Tendsto (fun i => ∫ x, ∫ y, modulate (p i) f (x, y)) l
      (𝓝 (∫ _ : X, (0:ℂ))) by
    rw [integral_zero] at ht
    exact ht.congr' (hp.mono fun _ hp => (integral_prod _ (int_modulate hp hf)).symm)
  refine tendsto_integral_filter_of_dominated_convergence _
    (hp.mono fun _ hp => (int_modulate hp hf).integral_prod_left.aestronglyMeasurable)
    (.of_forall fun i => .of_forall fun x => (norm_integral_le_integral_norm _).trans
      (by simp [norm_modulate]))
    hf.norm.integral_prod_left ?_
  filter_upwards [h, hf.prod_right_ae] with x h hi using h hi

lemma vanish_moving {f : X → ℂ} (hf : Integrable f)
    {p : I → X → ℝ} (hp : ∀ᶠ i in l, AEStronglyMeasurable (p i))
    {g : I → X → ℂ} (hg : ∀ᶠ i in l, Integrable (g i))
    (he : ∀ᵐ x, Tendsto (fun i => g i x) l (𝓝 (f x)))
    {B : X → ℝ} (hb : Integrable B) (hb' : ∀ᶠ i in l, ∀ᵐ x, ‖g i x‖ ≤ B x)
    (h : Tendsto (fun i => ∫ x, modulate (p i) f x) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, modulate (p i) (g i) x) l (𝓝 0) := by
  have ht : Tendsto (fun i => ∫ x, modulate (p i) (g i - f) x) l (𝓝 (∫ _ : X, (0:ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hb.add hf.norm) ?_
    · filter_upwards [hp, hg] with i hp hg using (int_modulate hp (hg.sub hf)).1
    · exact hb'.mono fun i h => h.mono fun x h => by
        rw [norm_modulate]
        exact (norm_sub_le ..).trans (add_le_add_left h _)
    · exact he.mono fun x h => by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [norm_modulate, Pi.sub_apply]
        simpa using (h.sub_const (f x)).norm
  rw [integral_zero] at ht
  have t := ht.add h
  rw [add_zero] at t
  refine t.congr' ?_
  filter_upwards [hp, hg] with i hp hg
  rw [← integral_add (int_modulate hp (hg.sub hf)) (int_modulate hp hf)]
  simp only [modulate, Pi.sub_apply, ← mul_add, sub_add_cancel]

def covector (ζ : V 2) : V 2 →L[ℝ] ℝ where
  toFun y := ζ ⬝ᵥ y
  map_add' := dotProduct_add ζ
  map_smul' := fun c y => dotProduct_smul c ζ y
  cont := continuous_const.dotProduct continuous_id

lemma norm_le_covector (ζ : V 2) : ‖ζ‖ ≤ ‖covector ζ‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  have h := (covector ζ).le_opNorm (Pi.single i 1)
  change ‖ζ ⬝ᵥ _‖ ≤ _ at h
  simpa [Pi.norm_single] using h

def meter (a : ℝ) (w : V 2) (v : Pair) := a * beat v + w ⬝ᵥ v.1

lemma vanish_front {a : I → ℝ} (ha : Tendsto (fun i => ‖a i‖) l atTop)
    (w : I → V 2) {f : Pair → ℂ} (hf : Integrable f) :
    Tendsto (fun i => ∫ v, modulate (meter (a i) (w i)) f v) l (𝓝 0) := by
  apply vanish_fibers hf (.of_forall fun _ =>
    ((continuous_const.mul continuous_beat).add
      (continuous_const.dotProduct continuous_fst)).aestronglyMeasurable)
  filter_upwards [Measure.ae_ne (volume : Measure (V 2)) 0] with ζ hζ
  intro _
  let c i := w i ⬝ᵥ ζ - a i * (ζ ⬝ᵥ ζ / 2)
  let k i := a i • covector ζ
  have hk : Tendsto (fun i => ‖k i‖) l atTop := by
    simp only [k, norm_smul]
    exact ha.atTop_mul_const ((norm_pos_iff.mpr hζ).trans_le (norm_le_covector _))
  have e i y : meter (a i) (w i) (ζ, y) = c i + k i y := by
    rw [meter, beat_eq]
    change _ = _ - _ + a i * (ζ ⬝ᵥ y)
    ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  change Tendsto (fun i => ‖∫ y, cis (meter (a i) (w i) (ζ, y)) * f (ζ, y)‖) l _
  simp_rw [e, cis_add, mul_assoc, integral_const_mul, norm_mul, norm_cis, one_mul]
  exact tendsto_zero_iff_norm_tendsto_zero.mp (rl hk (fun y => f (ζ, y)))

lemma vanish_side {a : I → ℝ} {b} (ha : Tendsto a l (𝓝 b))
    {w : I → V 2} (hw : Tendsto (fun i => ‖w i‖) l atTop)
    {f : Pair → ℂ} (hf : Integrable f) :
    Tendsto (fun i => ∫ v, modulate (meter (a i) (w i)) f v) l (𝓝 0) := by
  let g t := modulate (fun v => t * beat v) f
  have hi t : Integrable (g t) :=
    int_modulate (continuous_const.mul continuous_beat).aestronglyMeasurable hf
  let k i := (covector (w i)).comp (ContinuousLinearMap.fst ℝ (V 2) (V 2))
  suffices ht : Tendsto (fun i => ∫ v, modulate (k i) (g (a i)) v) l (𝓝 0) by
    refine ht.congr fun i => integral_congr_ae (.of_forall fun v => ?_)
    rw [modulate, modulate, meter, add_comm, cis_add, mul_assoc]
    rfl
  refine vanish_moving (hi b) (.of_forall fun i => (k i).continuous.aestronglyMeasurable)
    (.of_forall fun _ => hi _) (.of_forall fun v =>
      ((continuous_cis.tendsto _).comp (ha.mul_const _)).mul_const (f v))
    hf.norm (.of_forall fun _ => .of_forall fun _ => (norm_modulate ..).le) ?_
  have hc : Tendsto (fun i => ‖covector (w i)‖) l atTop :=
    tendsto_atTop_mono (fun _ => norm_le_covector _) hw
  refine (rl hc (fun ζ => ∫ y, g b (ζ, y))).congr fun i => Eq.symm ?_
  refine (integral_prod _ (int_modulate (k i).continuous.aestronglyMeasurable (hi b))).trans ?_
  exact integral_congr_ae (.of_forall fun ζ => integral_const_mul
    (cis ((covector (w i)) ζ)) (fun y => g b (ζ, y)))

lemma vanish_pair {z : I → V 3} (hz : Tendsto (fun i => ‖z i‖) l atTop)
    {s : I → ℝ} {b} (hb : b ≠ 0) (hs : Tendsto s l (𝓝 b))
    {f : Pair → ℂ} (hf : Integrable f) :
    Tendsto (fun i => ∫ v, modulate (meter (s i * z i 0) (sp (z i))) f v) l (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun i hi => ?_
  let a n := z (i n) 0
  by_cases ha : Tendsto (fun n => ‖a n‖) atTop atTop
  · refine ⟨id, vanish_front ?_ _ hf⟩
    simp only [norm_mul]
    exact (hs.norm.comp hi).pos_mul_atTop (norm_pos_iff.mpr hb) ha
  rw [tendsto_atTop] at ha
  push Not at ha
  obtain ⟨r, hr⟩ := ha
  obtain ⟨c, -, m, hm, hc⟩ := (isCompact_closedBall (0:ℝ) r).tendsto_subseq' (x := a)
    (hr.mono fun n h => by rw [Metric.mem_closedBall, dist_zero_right]; exact h.le)
  have h := hi.comp hm.tendsto_atTop
  refine ⟨m, vanish_side ((hs.comp h).mul hc) ?_ hf⟩
  rw [tendsto_atTop]
  intro R
  filter_upwards [tendsto_atTop.mp (hz.comp h) (max R (‖c‖+1)),
    hc.norm.eventually (gt_mem_nhds (lt_add_one _))] with n hn hn'
  have e := norm_tx (a (m n)) (sp (z (i (m n))))
  rw [show a (m n) = _ from rfl, tx_sp] at e
  refine le_trans (le_max_left _ (‖c‖+1))
    ((le_max_iff.mp (hn.trans_eq e)).resolve_left ?_)
  exact fun h => hn'.not_ge ((le_max_right ..).trans h)

end Decay

variable {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
variable {R : I → ℝ → ℝ} {B : I → Sheet}

structure Converges (l : Filter I) (r : ℝ → ℝ) (b : Sheet)
    (R : I → ℝ → ℝ) (B : I → Sheet) : Prop where
  limit : Limit l 1 (pitch r) (density b) (fun i => pitch (R i)) (fun i => density (B i))
  slope : ∀ᵐ k, r k ≠ 0 ∧ Tendsto (fun i => R i k) l (𝓝 (r k))

lemma Converges.tends (h : Converges l r b R B) (x) :
    TendsCAt ∞ l (fun i => green (R i) (B i)) (green r b) x :=
  (h.limit.tends_osc x).clm Complex.reCLM

lemma Valid.int_symbol (h : Valid r b) {s : List (Fin 3)} (hs : s ≠ []) :
    Integrable (fun v => symbol s (pitch r v) * density b v) := by
  simpa only [dotProduct_zero, cis_zero, one_mul] using (h.pds hs 0).integrable

theorem Converges.decay (h : Converges l r b R B)
    {z : I → V 3} (hz : Tendsto (fun i => ‖z i‖) l atTop)
    {s : List (Fin 3)} (hs : s ≠ []) :
    Tendsto (fun i => pds s (green (R i) (B i)) (z i)) l (𝓝 0) := by
  let p i v := pitch (R i) v ⬝ᵥ z i
  have ev := h.limit.eventually_moments
  have hp : ∀ᶠ i in l, AEStronglyMeasurable (p i) :=
    ev.mono fun _ h => (continuous_id.dotProduct continuous_const).comp_aestronglyMeasurable h.freq
  let g i v := symbol s (pitch (R i) v) * density (B i) v
  suffices ht : Tendsto (fun i => ∫ v, modulate (p i) (g i) v) l (𝓝 0) from
    ((Complex.continuous_re.tendsto 0).comp ht).congr' (ev.mono fun i h => (Valid.pds h hs (z i)).value.symm)
  have hi := Valid.int_symbol h.limit.base hs
  obtain ⟨A, ha, bound⟩ := h.limit.bound s.length (.inr (by simpa))
  refine vanish_moving (g := g) hi hp (ev.mono fun _ h => Valid.int_symbol h hs) ?_ ha ?_
    (vanish_fibers hi hp ?_)
  · refine h.limit.tends.mono fun v ht => ?_
    rw [nhds_prod_eq] at ht
    have u := (((continuous_symbol s).tendsto _).comp ht.fst).mul ht.snd
    exact u
  · refine bound.mono fun i h => h.mono fun v h => ?_
    dsimp only [g]; rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (norm_symbol_le ..) (norm_nonneg _)).trans h
  · filter_upwards [h.slope] with k hk
    have e i v : p i (k, v) = meter (R i k * z i 0) (sp (z i)) v := by
      conv_lhs => unfold p pitch; rw [← tx_sp (z i), Pulse.tx_dot]
      rw [meter, dotProduct_comm]
      ring
    simp only [modulate, e]
    exact fun hi => vanish_pair hz hk.1 hk.2 hi

/-! ## Moment bounds

Here are convenient sufficient conditions for `Valid` and `Converges`.
All natural powers of the scaled spectral weight against absolute
amplitude should admit an envelope in the transverse variable.
-/

lemma mp_pairs : MeasurePreserving (fun p : Pair => (p.2, p.2-p.1)) :=
  ((MeasurePreserving.id _).skew_product (g := fun y ζ : V 2 => y-ζ)
    (measurable_fst.sub measurable_snd)
    (.of_forall fun y => (Measure.measurePreserving_sub_left volume y).map_eq)).comp
    Measure.measurePreserving_swap

/-- A truncated singularity. -/
def kernel (a R : ℝ) : V 2 → ℝ :=
  {ζ | rad ζ ≤ R}.indicator (fun ζ => rad ζ ^ (-a))

lemma integrable_kernel {a} (ha : 0 ≤ a) (ha' : a < 2) (R) :
    Integrable (kernel a R) := by
  have hi : IntegrableOn (fun ζ : V 2 => rad ζ ^ (-a)) (Metric.ball 0 (R+1)) := by
    refine integrableOn_ball_of_norm_le_rpow (α := a) (C := 1)
      (by simp [V]) (by simpa [V]) (.of_forall fun ζ => ?_)
      ((continuous_rad.measurable.pow_const _).aestronglyMeasurable)
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (rad_nonneg ζ) _)]
    rcases eq_or_ne ζ 0 with rfl|h
    · simp
    exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr h) (norm_le_rad _) (by linarith)
  exact (hi.mono_set fun ζ h => mem_ball_zero_iff.mpr
    (((norm_le_rad ζ).trans h).trans_lt (lt_add_one _))).integrable_indicator
      (isCompact_rad_le R).measurableSet

lemma kernel_nonneg (a R ζ) : 0 ≤ kernel a R ζ :=
  indicator_nonneg (fun ζ _ => Real.rpow_nonneg (rad_nonneg ζ) _) _

structure Tame (t : V 2 → ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ t y
  bound : ∃ C, ∀ y, t y ≤ C
  int : Integrable t

lemma Tame.pair {t} (ht : Tame t) :
    Integrable (fun v : Pair => t v.2 * t (v.2-v.1) / rad v.1) := by
  obtain ⟨C, hc⟩ := ht.bound
  have hi : Integrable (fun v : Pair => t v.2 * t (v.2-v.1)) :=
    (mp_pairs.integrable_comp (ht.int.mul_prod ht.int).1).mpr (ht.int.mul_prod ht.int)
  refine (hi.add (((integrable_kernel zero_le_one (by norm_num) 1).mul_prod
    (ht.int.mul_const C)))).mono'
      (hi.aemeasurable.div ((continuous_rad.comp continuous_fst).aemeasurable)).aestronglyMeasurable ?_
  refine .of_forall fun ⟨ζ, y⟩ => ?_
  have h0 := mul_nonneg (ht.nonneg y) (ht.nonneg (y-ζ))
  change ‖t y * t (y-ζ) / rad ζ‖ ≤ _ + kernel 1 1 ζ * (t y * C)
  rw [Real.norm_of_nonneg (div_nonneg h0 (rad_nonneg _))]
  by_cases h : rad ζ ≤ 1
  · simp only [kernel, indicator_of_mem (show ζ ∈ {ζ | rad ζ ≤ 1} from h),
      Real.rpow_neg_one]
    apply le_add_of_nonneg_of_le h0
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hc _) (ht.nonneg _))
      (inv_nonneg.mpr (rad_nonneg _))
  · simp only [kernel, indicator_of_notMem (show ζ ∉ {ζ | rad ζ ≤ 1} from h),
      zero_mul, add_zero]
    exact div_le_self h0 (le_of_not_ge h)

/-- Allowed dispersion on support: `|r k| ≤ k⁻¹`. -/
def cost (k : ℝ) (y : V 2) :=
  1 + rad y + rad y ^ 2 / k

lemma one_le_cost {k} (hk : 0 < k) (y) : 1 ≤ cost k y :=
  (le_add_of_nonneg_right (rad_nonneg y)).trans (le_add_of_nonneg_right (by positivity))

lemma bounds_beat (ζ y) :
    |beat (ζ, y)| ≤ (rad y^2 + rad (y-ζ)^2)/2 ∧
    |beat (ζ, y)| ≤ rad ζ * (rad y + rad (y-ζ))/2 := by
  rw [beat, abs_div]; norm_num
  constructor
  · gcongr
    exact abs_sub_le_iff.mpr ⟨by nlinarith, by nlinarith⟩
  · have h := abs_rad_sub_rad_le y (y-ζ)
    rw [sub_sub_cancel] at h
    have h' := add_nonneg (rad_nonneg y) (rad_nonneg (y-ζ))
    rw [sq_sub_sq, abs_mul, abs_of_nonneg h', mul_comm]
    gcongr

lemma bounds_pitch {k} (hk : 0 < k) (hr : |r k| ≤ k⁻¹) (ζ y) :
    let C := cost k y * cost k (y-ζ)
    ‖pitch r (k, ζ, y)‖ ≤ C ∧
    ‖pitch r (k, ζ, y)‖ ≤ C * rad ζ * (1 + (√k)⁻¹) := by
  intro C
  have hc : 1 + rad y + rad (y-ζ) + (rad y^2+rad (y-ζ)^2)/k ≤ C := by
    rw [add_div]
    dsimp [C, cost]
    have a := one_le_cost hk y
    have b := one_le_cost hk (y-ζ)
    unfold cost at a b
    nlinarith only [a, b]
  have h0 : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_cost hk _) (one_le_cost hk _)
  have hy := rad_nonneg y
  have hy' := rad_nonneg (y-ζ)
  have hζ := rad_nonneg ζ
  have hn : 0 ≤ (rad y^2+rad (y-ζ)^2)/k := by positivity
  obtain ⟨a, b⟩ := bounds_beat ζ y
  rw [pitch, norm_tx, Real.norm_eq_abs, abs_mul]
  refine ⟨max_le (le_trans (mul_le_mul hr a (abs_nonneg _) (by positivity)) ?_)
    ((norm_le_rad ζ).trans ?_),
    max_le (le_trans (mul_le_mul hr b (abs_nonneg _) (by positivity)) ?_)
    ((norm_le_rad ζ).trans ?_)⟩
  · rw [← div_eq_inv_mul, div_right_comm]
    linarith
  · have e := rad_sub_le y (y-ζ)
    rw [sub_sub_cancel] at e
    linarith
  · have m : (rad y + rad (y-ζ))/2 ≤ C * √k := by
      rw [← div_le_iff₀ (Real.sqrt_pos.mpr hk), div_right_comm, add_div]
      rw [add_div, ← Real.sq_sqrt hk.le, ← div_pow, ← div_pow] at hc
      linarith only [hc, hy, hy', sq_nonneg (rad y/√k-1/4), sq_nonneg (rad (y-ζ)/√k-1/4)]
    calc
      _ = k⁻¹ * (rad ζ * ((rad y + rad (y-ζ))/2)) := by ring
      _ ≤ k⁻¹ * (rad ζ * (C * √k)) := by gcongr
      _ = C * rad ζ * (√k)⁻¹ := by field_simp; rw [Real.sq_sqrt hk.le]; ring
      _ ≤ _ := by gcongr; simp
  · exact (le_mul_of_one_le_left hζ h0).trans (le_mul_of_one_le_right (by positivity) (by simp))

structure Guard (K : ℝ) (T : ℕ → V 2 → ℝ) (r : ℝ → ℝ) (b : Sheet) : Prop where
  slope : Measurable r
  meas : Measurable (Function.uncurry b)
  band : ∀ k y, b k y ≠ 0 → k ∈ Ioc 0 K ∧ |r k| ≤ k⁻¹
  tame : ∀ n, Tame (T n)
  weight : ∀ n k y, b k y ≠ 0 → cost k y ^ n * ‖b k y‖ ≤ T n y

def strip (K : ℝ) := (Ioc 0 K).indicator (fun k => 1+(√k)⁻¹)

def major (K : ℝ) (T : V 2 → ℝ) (v : Trio) :=
  strip K v.1 * (T v.2.2 * T (v.2.2 - v.2.1) / rad v.2.1)

lemma Tame.integrable_major {T} (h : Tame T) (K) : Integrable (major K T) := by
  have hi : Integrable (strip K) := by
    unfold strip
    simp only [Real.sqrt_eq_rpow]
    rw [integrable_indicator_iff measurableSet_Ioc]
    apply (integrableOn_const (measure_Ioc_lt_top.ne)).add
    have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := K)
      (show -1 < -(1/2:ℝ) by norm_num)
    exact hi.1.congr_fun (fun k hk => Real.rpow_neg hk.1.le _) measurableSet_Ioc
  exact hi.mul_prod h.pair

variable {K : ℝ} {T : ℕ → V 2 → ℝ}

lemma Guard.bound (h : Guard K T r b) (n : ℕ) (hn : n ≠ 0) (v) :
    ‖pitch r v‖ ^ n * ‖density b v‖ ≤ major K (T n) v := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨k, ζ, y⟩ := v
  have hζ := rad_nonneg ζ
  have t := (h.tame n.succ).nonneg (y-ζ)
  have t' := (h.tame n.succ).nonneg y
  simp only [density, product, norm_div, norm_mul, RCLike.norm_conj, norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hζ, major]
  by_cases hp : b k y = 0 ∨ b k (y-ζ) = 0
  · have hs : 0 ≤ strip K k := indicator_nonneg (fun _ _ => by positivity) k
    rcases hp with hp | hp <;> simp [hp] <;> positivity
  push Not at hp
  obtain ⟨hk, hr⟩ := h.band k y hp.1
  rw [strip, indicator_of_mem hk, pow_succ]
  set C := cost k y * cost k (y-ζ)
  obtain ⟨a, c⟩ := bounds_pitch hk.1 hr ζ y
  let s := 1 + (√k)⁻¹
  have hs : 0 ≤ s := by unfold s; positivity
  have hC : 0 ≤ C := (norm_nonneg _).trans a
  calc
    _ ≤ C^n * (C * rad ζ * s) * (‖b k y‖ * ‖b k (y-ζ)‖ / rad ζ ^ 2) := by gcongr
    _ = s * ((cost k y ^ (n+1) * ‖b k y‖) * (cost k (y-ζ) ^ (n+1) * ‖b k (y-ζ)‖) / rad ζ) := by
      rcases eq_or_ne (rad ζ) 0 with he|he
      · simp [he]
      dsimp [C]
      rw [mul_pow]
      field_simp
      ring
    _ ≤ _ := by
      have u := one_le_cost hk.1 (y-ζ)
      gcongr
      · exact h.weight _ _ _ hp.1
      · exact h.weight _ _ _ hp.2

lemma Guard.valid (h : Guard K T r b) : Valid r b := by
  have hp : Measurable (pitch r) := by
    refine Measurable.of_eval (Fin.cases ?_ ?_)
    · exact (h.slope.comp measurable_fst).mul (continuous_beat.measurable.comp measurable_snd)
    · exact fun i => (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
  have ha : Measurable (density b) := by
    have hx : Measurable (fun v : Trio => v.2.1) := measurable_fst.comp measurable_snd
    have hy : Measurable (fun v : Trio => v.2.2) := measurable_snd.comp measurable_snd
    exact ((h.meas.comp (measurable_fst.prodMk hy)).mul (Complex.continuous_conj.measurable.comp
      (h.meas.comp (measurable_fst.prodMk (hy.sub hx))))).div
      ((Complex.continuous_ofReal.measurable.comp (continuous_rad.measurable.comp hx)).pow_const _)
  exact ⟨hp.aestronglyMeasurable, ha.aestronglyMeasurable, fun n hn =>
    ((h.tame n).integrable_major K).mono' (((hp.norm.pow_const n).mul ha.norm).aestronglyMeasurable)
      (.of_forall fun v => by simpa using h.bound n (by simpa using hn) v)⟩

omit [l.IsCountablyGenerated] in
lemma Guard.converges (h : Guard K T r b)
    (he : ∀ᶠ i in l, Guard K T (R i) (B i))
    (hr : ∀ᵐ k, r k ≠ 0 ∧ Tendsto (fun i => R i k) l (𝓝 (r k)))
    (hb : ∀ k y, Tendsto (fun i => B i k y) l (𝓝 (b k y))) :
    Converges l r b R B := by
  refine ⟨⟨h.valid, he.mono fun _ e => e.valid,
    fun n hn => ⟨_, (h.tame n).integrable_major K,
      he.mono fun _ e => .of_forall (e.bound n (by simpa using hn))⟩, ?_⟩, hr⟩
  have ae : ∀ᵐ v : Trio, Tendsto (fun i => R i v.1) l (𝓝 (r v.1)) :=
    Measure.quasiMeasurePreserving_fst.ae (hr.mono fun _ h => h.2)
  filter_upwards [ae] with v hv
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr (Fin.cases (hv.mul_const _)
    (fun _ => tendsto_const_nhds))) ?_
  exact ((hb _ _).mul ((Complex.continuous_conj.tendsto _).comp (hb _ _))).div_const _

/-- Decay through arbitrarily high jets of positive order, along
given points indexed by `I`. -/
structure Drops {d} (l : Filter I) (f : I → V d → ℝ) (x : I → V d) : Prop where
  cd : ∀ᶠ i in l, ContDiff ℝ ∞ (f i)
  tend : ∀ n : ℕ, Tendsto (fun i => iteratedFDeriv ℝ (n+1) (f i) (x i)) l (𝓝 0)

lemma Converges.drops (h : Converges l r b R B)
    {x : I → V 3} (hx : Tendsto (fun i => ‖x i‖) l atTop) :
    Drops l (fun i => green (R i) (B i)) x := by
  have hc := h.limit.eventually_moments.mono fun _ h => Valid.smooth h
  refine ⟨hc, fun n => ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun _ => norm_cmm_le_sum _)
  rw [show (0 : ℝ) = ∑ _ : Fin (n+1) → Fin 3, 0 from (Finset.sum_const_zero).symm]
  refine tendsto_finsetSum _ fun j _ => tendsto_zero_iff_norm_tendsto_zero.mp ?_
  exact (h.decay hx (s := List.ofFn j) (by simp)).congr'
    (hc.mono fun i hi => pds_ofFn (contDiff_infty.mp hi _).contDiffAt j)

variable {d d' : ℕ} {f : I → V d → ℝ} {x : I → V d}
section
omit [l.IsCountablyGenerated]

lemma Drops.comp {g : I → V d' →L[ℝ] V d} {g₀} {z : I → V d'}
    (hf : Drops l f (fun i => g i (z i))) (hg : Tendsto g l (𝓝 g₀)) :
    Drops l (fun i => f i ∘ g i) z := by
  refine ⟨hf.cd.mono fun i h => h.comp (g i).contDiff, fun n => ?_⟩
  have h := (hf.tend n).norm.mul (hg.norm.pow (n+1))
  rw [norm_zero, zero_mul] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [hf.cd] with i hi
  rw [(g i).iteratedFDeriv_comp_right (contDiff_infty.mp hi _) _ le_rfl]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans (by simp)

lemma Drops.mul (hf : Drops l f x) (c : ℝ) : Drops l (fun i z => c * f i z) x := by
  refine ⟨hf.cd.mono fun _ h => contDiff_const.mul h, fun n => ?_⟩
  have h := (hf.tend n).const_smul c
  rw [smul_zero] at h
  exact h.congr' (hf.cd.mono fun _ hi =>
    (iteratedFDeriv_const_smul_apply (a := c) (contDiff_infty.mp hi _).contDiffAt).symm)

lemma Drops.sum {J : Type*} [Fintype J] {g : J → I → V d → ℝ}
    (hg : ∀ j, Drops l (g j) x) :
    Drops l (fun i z => ∑ j, g j i z) x := by
  have he := eventually_all.mpr fun j => (hg j).cd
  refine ⟨he.mono fun i hi => ContDiff.sum fun j _ => hi j, fun n => ?_⟩
  have h := tendsto_finsetSum Finset.univ fun j _ => (hg j).tend n
  rw [Finset.sum_const_zero] at h
  refine h.congr' (he.mono fun i hi => ?_)
  beta_reduce
  rw [iteratedFDeriv_sum (fun j _ => contDiff_infty.mp (hi j) _), Finset.sum_apply]

lemma Drops.grad (hf : Drops l f x) :
    Tendsto (fun i => fderiv ℝ (f i) (x i)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa using (hf.tend 0).norm

lemma Drops.small (hf : Drops l f x) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, jnorm n (fderiv ℝ (f i)) (x i) ≤ ε := by
  have h k : ∀ᶠ i in l, ‖iteratedFDeriv ℝ (k+1) (f i) (x i)‖ ≤ ε :=
    (tendsto_zero_iff_norm_tendsto_zero.mp (hf.tend k)).eventually (ge_mem_nhds hε)
  filter_upwards [eventually_all.mpr (fun k : Fin (n+1) => h k)] with i hi
  exact jnorm_le_iff.mpr fun k hk => by
    rw [norm_iteratedFDeriv_fderiv]; exact hi ⟨k, Nat.lt_succ_of_le hk⟩

/-! ## Application: the impulse potential -/

def canopy (A C : ℝ) (n : ℕ) : V 2 → ℝ :=
  {y | rad y ≤ A}.indicator (fun _ => (1+3*A)^n * C)

lemma guard_band (hb : Measurable (Function.uncurry b))
    {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (hm : ∀ k y, ‖b k y‖ ≤ C)
    (hs : ∀ k y, b k y ≠ 0 → 0 < k ∧ slow k y + k/2 ≤ A) :
    Guard (2*A) (canopy A C) (·⁻¹) b where
  slope := measurable_id.inv
  meas := hb
  band k y hn := by
    obtain ⟨hk, h⟩ := hs k y hn
    have : 0 ≤ slow k y := by unfold slow; positivity
    exact ⟨⟨hk, by linarith⟩, (abs_of_pos (inv_pos.mpr hk)).le⟩
  tame n := by
    have ht : 0 ≤ (1+3*A)^n * C := by positivity
    exact ⟨indicator_nonneg (fun _ _ => by positivity),
      ⟨(1+3*A)^n * C, fun y => by by_cases hy : rad y ≤ A <;> simp [canopy, hy, ht]⟩,
      (integrableOn_const (isCompact_rad_le A).measure_lt_top.ne).integrable_indicator
        (isCompact_rad_le A).measurableSet⟩
  weight n k y hn := by
    obtain ⟨hk, h⟩ := hs k y hn
    have hy := (rad_le_shell hk y).trans h
    rw [canopy, indicator_of_mem (show y ∈ {y | rad y ≤ A} from hy)]
    have e : rad y^2 / k = 2 * slow k y := by rw [slow]; ring
    exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans (one_le_cost hk _)) (by rw [cost]; linarith) _)
      (hm k y) (norm_nonneg _) (by positivity)

variable {p : Profile} {O : Mat 3 3}

lemma guard_screen (hp : Good p) (ho : Ortho O) {A C : ℝ} (ha : 0 ≤ A)
    (hb : Band p A) (hc : ∀ ξ, ‖p ξ‖ ≤ C) (i j) :
    Guard (2*A) (canopy A (16*C)) (·⁻¹) (screen p O i j) := by
  have : 0 ≤ C := (norm_nonneg _).trans (hc 0)
  refine guard_band (measurable_screen ho hp i j) ha (by positivity)
    (fun k y => (norm_screen ho p i j k y).trans
      (mul_le_mul_of_nonneg_left (hc _) (by norm_num))) ?_
  intro k y h
  have ⟨hk, hn⟩ := screen_support h
  rw [← ho.rad_mode hk]
  exact ⟨hk, (hb _ hn).2⟩

lemma converges_screen_fixed (hp : Good p) (ho : Ortho O) (i j) :
    Converges l (·⁻¹) (screen p O i j) (fun _ => (·⁻¹)) (fun _ => screen p O i j) := by
  obtain ⟨A, ha, hb⟩ := hp.band
  obtain ⟨C, hc⟩ := hp.cd.continuous.bounded_above_of_compact_support hp.compactSupport
  have h := guard_screen hp ho ha.le hb hc i j
  exact h.converges (.of_forall fun _ => h)
    ((Measure.ae_ne _ _).mono fun _ hk => ⟨inv_ne_zero hk, tendsto_const_nhds⟩)
    (fun _ _ => tendsto_const_nhds)

lemma valid_screen (hp : Good p) (ho : Ortho O) (i j) :
    Valid (·⁻¹) (screen p O i j) :=
  (converges_screen_fixed (l := pure ()) hp ho i j).limit.base

def plane (p : Profile) (O : Mat 3 3) (x : V 3) :=
  ∑ i, ∑ j, π * green (·⁻¹) (screen p O i j) x

lemma cd_plane (hp : Good p) (ho : Ortho O) : ContDiff ℝ ∞ (plane p O) :=
  ContDiff.sum fun _ _ => ContDiff.sum fun _ _ => contDiff_const.mul (valid_screen hp ho ..).smooth

lemma pds_sum' {J : Type*} [Fintype J] {g : J → V d → ℝ}
    (hg : ∀ j, ContDiff ℝ ∞ (g j)) (s x) :
    pds s (fun z => ∑ j, g j z) x = ∑ j, pds s (g j) x := by
  rw [show (fun z => ∑ j, g j z) = ∑ j, g j from funext fun _ => (Finset.sum_apply ..).symm]
  exact pds_sum fun j _ => (contDiff_infty.mp (hg j) _).contDiffAt

lemma pds_plane (hp : Good p) (ho : Ortho O) (s x) :
    pds s (plane p O) x =
      ∑ i, ∑ j, π * pds s (green (·⁻¹) (screen p O i j)) x := by
  have hc i j := (contDiff_const (c := π)).mul (valid_screen hp ho i j).smooth
  unfold plane
  rw [pds_sum' (fun i => ContDiff.sum fun j _ => hc i j)]
  simp_rw [pds_sum' (hc _), pds_const_mul]

lemma poisson_plane (hp : Good p) (ho : Ortho O) (x) :
    -transverse (plane p O) x = ∑ i, ∑ j, radiation (screen p O i j) x := by
  simp_rw [← (valid_screen hp ho ..).radiation x]
  have e f : transverse f x = ∑ i : Fin 2, pds [i.succ, i.succ] f x := rfl
  simp_rw [e, pds_plane hp ho, mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
  rw [neg_inj]
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma potential_plane (hp : Good p) (ho : Ortho O) :
    Potential p (normal O) (fun z => plane p O (project O z)) := by
  have hc : ContDiff ℝ 2 (plane p O) := (cd_plane hp ho).of_le (by decide)
  have hc' := hc.comp (project O).contDiff
  refine ⟨hc', by simp [plane, green_origin], fun z t => by simp [ho.project_L],
    (ho.decay_iff hc' hc rfl).mpr ?_, _, linear_phase ho hp, fun z => ?_⟩
  · have ht : Tendsto (fun x : V 3 => ‖x‖) (cocompact _) atTop := by
      rw [tendsto_norm_atTop_iff_cobounded, Metric.cobounded_eq_cocompact]
      exact tendsto_id
    have : (cocompact (V 3)).IsCountablyGenerated := by
      rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]; infer_instance
    exact (Drops.sum fun i => Drops.sum fun j =>
      ((converges_screen_fixed hp ho i j).drops ht).mul π).grad
  · rw [ho.trace_hessian hc, poisson_plane hp ho, energy_line ho hp]

theorem phi_plane (hp : Good p) (ho : Ortho O) :
    phi p (normal O) = fun z => plane p O (project O z) :=
  potential_unique ho.unit (Classical.epsilon_spec ⟨_, potential_plane hp ho⟩) (potential_plane hp ho)

end

variable {X : Type} [TopologicalSpace X] {s : Set X} {P : X → Profile}

lemma phi_along (hp : Family P s)
    {Y : I → X} {x} (hx : x ∈ s) (hy : Tendsto Y l (𝓝[s] x))
    {N : I → V 3} {n} (hn : rad n = 1)
    (ht : Tendsto N l (𝓝[{m : V 3 | rad m = 1}] n)) :
    (∀ z, TendsCAt ∞ l (fun i => phi (P (Y i)) (N i)) (phi (P x) n) z) ∧
      ∀ z : I → V 4, Tendsto (fun i => ‖sp (z i) - z i 0 • N i‖) l atTop →
        ∀ k {ε : ℝ}, 0 < ε →
          ∀ᶠ i in l, jnorm k (fderiv ℝ (phi (P (Y i)) (N i))) (z i) ≤ ε := by
  obtain ⟨F, hc, hf⟩ := frame_section n
  have ⟨ho, em⟩ := hf.self_of_nhds hn
  let A i := F (N i)
  have na := ht.mono_right nhdsWithin_le_nhds
  have ha : Tendsto A l (𝓝 (F n)) := hc.tendsto.comp na
  have hproj := (continuous_project.tendsto _).comp ha
  have ev : ∀ᶠ i in l, Ortho (A i) ∧ normal (A i) = N i :=
    (ht.eventually self_mem_nhdsWithin).mp (na.eventually hf)
  have eg := (hy.eventually self_mem_nhdsWithin).mono fun _ h => hp.good _ h
  have eq : ∀ᶠ i in l, phi (P (Y i)) (N i) =
      fun z => plane (P (Y i)) (A i) (project (A i) z) := by
    filter_upwards [ev, eg] with i a g
    exact a.2 ▸ phi_plane g a.1
  have conv j k : Converges l (·⁻¹) (screen (P x) (F n) j k) (fun _ => (·⁻¹))
      (fun i => screen (P (Y i)) (A i) j k) := by
    obtain ⟨C, hc, hm⟩ := family_bound hp hx
    have hm0 := mem_of_mem_nhdsWithin hx hm
    refine (guard_screen (hp.good x hx) ho hc.le hm0.1 hm0.2 j k).converges ?_
      ((Measure.ae_ne _ _).mono fun _ hk => ⟨inv_ne_zero hk, tendsto_const_nhds⟩) ?_
    · filter_upwards [ev, eg, hy.eventually hm] with i a g b
      exact guard_screen g a.1 hc.le b.1 b.2 j k
    · intro u y
      rcases le_or_gt u 0 with h|h
      · simp only [screen_off h]
        exact tendsto_const_nhds
      exact tendsto_screen ho
        (fun _ ξ hz => (hp.tends _ hx ξ).tendsto.comp (hy.prodMk hz))
        ha h tendsto_const_nhds tendsto_const_nhds j k
  constructor
  · intro z
    have hs w : TendsCAt ∞ l (fun i => plane (P (Y i)) (A i)) (plane (P x) (F n)) w :=
      TendsCAt.sum fun j _ => TendsCAt.sum fun k _ =>
        tendsCAt_fixed.mul ((conv j k).tends w)
    refine (((tendsCAt_const hproj).clm_apply (tendsCAt_id (x := z))).andThen (hs _)).congr
      ((tendsto_fst.eventually eq).mono fun _ h => congrFun h.symm _) ?_
    have e : phi (P x) n = fun z => plane (P x) (F n) (project (F n) z) :=
      (congrArg (phi (P x)) em.symm).trans (phi_plane (hp.good _ hx) ho)
    exact .of_forall (congrFun e.symm)
  · intro z hz k ε hε
    have hz' : Tendsto (fun i => ‖project (A i) (z i)‖) l atTop := by
      refine tendsto_norm_cocompact_atTop.comp (rad_escape.mpr (tendsto_atTop_mono' l ?_ hz))
      refine ev.mono fun i a => ?_
      beta_reduce
      rw [a.1.rad_project, a.2]
      exact norm_le_rad _
    have d : Drops l (fun i => plane (P (Y i)) (A i)) (fun i => project (A i) (z i)) :=
      Drops.sum fun j => Drops.sum fun m => ((conv j m).drops hz').mul π
    filter_upwards [eq, (d.comp hproj).small k hε] with i e h
    rw [e]
    exact h

lemma potential_main {p : Profile} (hp : Good p) {n} (hn : rad n = 1) :
    Potential p n (phi p n) := by
  obtain ⟨O, ho, rfl⟩ := exists_frame hn
  rw [phi_plane hp ho]
  exact potential_plane hp ho

theorem potentialTheory : PotentialTheory where
  potential_phi := potential_main
  eq_phi hp _ hn _ h := potential_unique hn h (potential_main hp hn)
  cd_phi hp _ hn := by
    obtain ⟨O, ho, rfl⟩ := exists_frame hn
    rw [phi_plane hp ho]
    exact (cd_plane hp ho).comp (project O).contDiff
  tends_phi hp _ hx _ hn := (phi_along hp hx tendsto_fst hn tendsto_snd).1
  decay_phi {X} _ _ {s} {P} hp hs k {ε} hε := by
    by_contra! h
    choose Y hy N hn z hz bad using h
    obtain ⟨⟨x, n⟩, ⟨hx, hu⟩, m, hm, ht⟩ :=
      (hs.prod (isCompact_rad_eq (n := 3) 1)).tendsto_subseq
        (x := fun i => (Y i, N i)) (fun i => ⟨hy i, hn i⟩)
    let a i := (m i : ℝ)
    have ha : Tendsto a atTop atTop := tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop
    rw [nhds_prod_eq] at ht
    have ht1 := ht.fst
    have ht2 := ht.snd
    have ht₁ : Tendsto (Y ∘ a) atTop (𝓝[s] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht1, .of_forall fun _ => hy _⟩
    have ht₂ : Tendsto (N ∘ a) atTop (𝓝[{m : V 3 | rad m = 1}] n) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht2, .of_forall fun _ => hn _⟩
    obtain ⟨i, hi⟩ := ((phi_along hp hx ht₁ hu ht₂).2 (z ∘ a)
      (tendsto_atTop_mono (fun i => hz (a i)) ha) k hε).exists
    exact (bad (a i)).not_ge hi

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Profile.Lab.potentialTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Profile.Lab
