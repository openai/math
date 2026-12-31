module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP.Gain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP.Impl -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct -- internal
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral -- internal
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier -- internal
import Mathlib.Analysis.Calculus.ParametricIntegral

-- internal

/-!
# Quadratic stationary phase

Exports quantitative nonstationary phase from `Gain`; proves here:

* `dom_quad`: elliptic chirp `cis(π*x^2)`, first term via Gaussian integral.
* `dom_mixed`: mixed chirp `cis(x*y)`, all-order expansion via Taylor
  in a dilation of one variable, initialized by Fourier inversion.

Rescale by square root of frequency, leaving fixed quadratic phase
and amplitudes with derivative costs at worst bounded in the gauge.
`Quadratic.dom` is common to both: nonstationary gains handle tails.
`dom_lim` for removing cutoffs; `dom_mvt` for Taylor estimates.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP

set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology Real ContDiff Accelerate FastAdditive

open scoped Price
open Gauge

-- begin internal

namespace Chirp

variable {E F ι : Type} {g : Gauge}

theorem dom_lim [NormedAddCommGroup F] {b : ℋ (ℝ → F)} {y : ℋ F} {A : ℋ ℝ}
    (lim : Ev (Tendsto b atTop (𝓝 y)))
    (bound : ∀ R : ℋ ℝ, Ev (1 ≤ R) → g.Dom (b R) A) :
    g.Dom y A := by
  have h : Ev (∃ R : ℝ, 1 ≤ R ∧ ‖y‖ ≤ 2 * ‖b R‖) := by
    evt [lim]
    by_cases hy : ‖y‖ = 0
    · exact ⟨1, le_rfl, by price only [hy]⟩
    obtain ⟨R, hr, hlo⟩ := ((eventually_ge_atTop (1:ℝ)).and
      (lim.norm.eventually_const_le (show ‖y‖/2 < ‖y‖ by price only [hy]))).exists
    exact ⟨R, hr, by price only [hlo]⟩
  obtain ⟨R, hR⟩ := Ev.exists_iff.mp h
  exact ((bound R (Ev.and_iff.mp hR).1).norm.const_mul 2).mono_left
    (by evt [hR]; price only [hR.2])

section Radial

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]

theorem sym_linear {x : ℋ E} {k : ℕ∞} (L : E →L[ℝ] ℝ) :
    g.Sym k (fun y => L y) x 1 (1 + ‖x‖) := by
  refine (Drift.of_linear L fun i => (Dom.const _).mono ?_).sym
    ((Dom.self_norm.mono ?_).clm L)
  · evt []; simp only [Pi.one_apply, mul_one]; price
  · evt []; price

variable [Fintype ι]

structure Quadratic (φ : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  linear (i : ι) : ∃ L : E →L[ℝ] ℝ, pd i φ = L
  lower (x : E) : ‖x‖ ≤ ‖grd φ x‖

variable {φ : E → ℝ}

theorem Quadratic.gain (h : Quadratic φ) (n : ℕ) (x : ℋ E) :
    Gain g n φ x 1 1 1 (1 + ‖x‖)⁻¹ (1 + ‖x‖) := by
  refine ⟨(UCAt.of_ev (k := ⊤) (Ev.all h.smooth.contDiffAt)).lower le_top, ?_,
    Dom.of_le ?_, Dom.of_le ?_, ?_, Dom.of_le ?_, fun i => Dom.of_le ?_⟩
  · evt []; positivity
  · evt []; rw [one_mul]; price only [h.lower x]
  · evt []; price
  · intro i; obtain ⟨L, e⟩ := h.linear i
    simp only [Pi.one_apply, one_mul, e]
    exact sym_linear L
  · evt []; price
  · evt []; simp only [Pi.one_apply]; price

/-- Allow growth `⟨x⟩^p`; spend `p+q` derivatives. -/
theorem Quadratic.dom [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]
    [Measure.IsAddHaarMeasure (volume (α := E))]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (h : Quadratic φ)
    (p q : ℕ) (hq : Module.finrank ℝ E < q)
    {a : ℋ (E → F)} {A : ℋ ℝ}
    (cp : Ev (HasCompactSupport a))
    (ha : ∀ x : ℋ E, g.Sym (↑(p+q : ℕ)) a x 1 (A * (1 + ‖x‖)^p)) :
    g.Dom (osc φ a) A := by
  have : FiniteDimensional ℝ E := Axes.finiteDimensional
  let W (x : E) := (1 + ‖x‖) ^ (-(q:ℝ))
  have hi : Integrable W := integrable_one_add_norm (by exact_mod_cast hq)
  refine (dom_osc_weight (W := W) (T := A) (D := 1) (d := 1) (p+q)
    cp (Ev.all hi) (Dom.const _) ?_).congr_right (Ev.all (one_mul _))
  intro x _
  refine ⟨_, _, _, _, ha x, h.gain _ x, Dom.refl.congr_right ?_⟩
  evt []
  unfold W
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow, pow_add]
  field_simp

end Radial

section Cut

def χ : ContDiffBump (0:ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
def cut (R x : ℝ) := χ (R⁻¹ * x)

theorem cut_bound (R x : ℝ) : ‖cut R x‖ ≤ 1 := by
  unfold cut; rw [Real.norm_of_nonneg χ.nonneg]; exact χ.le_one

theorem cut_lim (x : ℝ) : Tendsto (fun R => cut R x) atTop (𝓝 1) := by
  have hz : χ 0 = 1 := χ.one_of_mem_closedBall (by simp [χ])
  simpa [Function.comp_def, cut, hz] using χ.continuous.continuousAt.tendsto.comp
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const x)

theorem cp_cut {R : ℝ} (hr : R ≠ 0) : HasCompactSupport (cut R) :=
  χ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero _ (inv_ne_zero hr))

theorem cd_cut (R : ℝ) : ContDiff ℝ ∞ (cut R) :=
  χ.contDiff.comp (contDiff_const.mul contDiff_id)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]

theorem cp_pds [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : HasCompactSupport f) (w : List ι) : HasCompactSupport (pds w f) := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact ih.fderiv_apply ℝ _

theorem sym_χ {x : ℋ ℝ} {k : ℕ∞} : g.Sym k χ x 1 1 := by
  refine ⟨UCAt.of_ev (Ev.all χ.contDiff.contDiffAt), fun w _ _ => ?_⟩
  have hc : Continuous (pds w χ) := continuous_iff_continuousAt.mpr fun y =>
    (CAt.pds (k := ⊤) (l := 0) χ.contDiff.contDiffAt w le_top).continuousAt
  obtain ⟨C, hC⟩ := (cp_pds χ.hasCompactSupport w).exists_bound_of_continuous hc
  refine Dom.of_const (C := C) ?_
  evt []
  simpa [Pi.one_def, List.map_const'] using hC x

theorem fits_cut {R : ℋ ℝ} {x : ℋ E} {k : ℕ∞}
    (hr : Ev (1 ≤ R)) (L : E →L[ℝ] ℝ) :
    g.Fits k (fun y => R⁻¹ * L y) x 1 1 := by
  refine Fits.of_linear (R⁻¹ • L) fun i j => ?_
  change g.Dom (1 * (R⁻¹ * L (axis E i))) 1
  refine Dom.of_const (C := |L (axis E i)|) ?_
  evt [hr]
  price +logs only [hr]

theorem sym_cut {R : ℋ ℝ} {x : ℋ E} {k : ℕ∞}
    (hr : Ev (1 ≤ R)) (L : E →L[ℝ] ℝ) :
    g.Sym k (fun y => cut R (L y)) x 1 1 :=
  sym_χ.comp (fits_cut hr L)

end Cut

theorem cut_integral [TopologicalSpace E] [MeasureSpace E] [OpensMeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {v : E → ℝ} (hf : Integrable f) (hv : Continuous v) :
    Tendsto (fun R => ∫ x, cut R (v x) • f x) atTop (𝓝 (∫ x, f x)) := by
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun R => ?_) (Eventually.of_forall fun R =>
    Eventually.of_forall fun x => ?_) hf.norm (Eventually.of_forall fun x => ?_)
  · exact (((cd_cut _).continuous.comp hv).aestronglyMeasurable).smul hf.aestronglyMeasurable
  · rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (cut_bound _ _)
  · simpa using (cut_lim (v x)).smul (tendsto_const_nhds (x := f x))

theorem dom_mvt [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℋ (ℝ → F)} {x A : ℋ ℝ}
    (hf : Ev (Differentiable ℝ f)) (h0 : Ev (f 0 = 0))
    (bound : ∀ y : ℋ ℝ, Ev (|y| ≤ |x|) → g.Dom (pd () f y) A) :
    g.Dom (f x) (A*x) := by
  obtain ⟨c, hc, h⟩ := Dom.uniform (x := pd () f) (p := fun y => |y| ≤ |x|)
    (a := fun _ => A) bound
  refine hc.apply ?_
  evt [hf, h0, h]
  have h' (y : ℝ) (hy : y ∈ Set.Icc (-|x|) |x|) : ‖deriv f y‖ ≤ c * |A| := by
    rw [← pd_real]; exact h.2 y (abs_le.mpr hy)
  have hzero : (0:ℝ) ∈ Set.Icc (-|x|) |x| := by price
  simpa [h0, abs_mul, mul_assoc] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y _ => hf y) h' (convex_Icc _ _) hzero (y := x) (abs_le.mp le_rfl)

/-!
### Elliptic

`sym_second`: improve a symbol estimate for amplitudes vanishing
through first order. We apply it to evenized difference `rem`.
Regularize the chirp with Gaussian damping (`kernel`, scale R).
In `dom_normalized`, take limits first in compact cutoff scale S
(with R fixed), then in R.
-/

namespace Elliptic

section OneDim

variable [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℋ (ℝ → F)} {x A : ℋ ℝ}

theorem sym_primitive {n : ℕ}
    (hc : ∀ y : ℋ ℝ, UCAt (n+1) f y) (h0 : Ev (f 0 = 0))
    (pdSym : ∀ y : ℋ ℝ, Ev (|y| ≤ |x|) → g.Sym n (pd () f) y 1 A)
    {y : ℋ ℝ} (hy : Ev (|y| ≤ |x|)) :
    g.Sym (n+1) f y 1 (A * (1+|x|)) := by
  have diff : Ev (Differentiable ℝ f) :=
    Ev.forall_iff.mpr fun z => (hc z).diff (by simp)
  refine Drift.sym (Drift.of_pd_succ (hc y) fun i => ?_) ?_
  · simp only [Pi.one_apply, mul_one]
    exact (pdSym y hy).mono (Dom.of_le (by evt []; rw [abs_mul]; price))
  · refine (dom_mvt (x := y) diff h0 fun z hz =>
      (pdSym z (by evt [hz, hy]; exact hz.trans hy)).val).mono ?_
    evt [hy]; rw [abs_mul, abs_mul]; price

theorem sym_second {b : ℋ ℝ}
    (ha : ∀ y : ℋ ℝ, g.Sym 4 f y (fun _ => b) A)
    (cost : g.Dom b 1)
    (h0 : Ev (f 0 = 0)) (dh0 : Ev (pd () f 0 = 0)) :
    g.Sym 4 f x 1 ((A*b^2) * (1 + ‖x‖)^2) := by
  have h1 (y : ℋ ℝ) := (ha y).pd () (l := 3) le_rfl
  have h2 (y : ℋ ℝ) : g.Sym 2 (pd () (pd () f)) y 1 ((A*b)*b) :=
    ((h1 y).pd () le_rfl).cost fun _ => cost
  simp only [sq, Real.norm_eq_abs, ← mul_assoc]
  exact sym_primitive (n := 3) (fun y => (ha y).uc) h0
    (fun _ => sym_primitive (n := 2) (fun y => (h1 y).uc) dh0 (fun y _ => h2 y)) (Ev.all le_rfl)

/-- Reflection-average remainder. -/
def rem (a : ℝ → F) (y : ℝ) :=
  (1/2:ℝ) • (a y + a (-y)) - a 0

theorem sym_rem {b : ℋ ℝ}
    (ha : ∀ y : ℋ ℝ, g.Sym 4 f y (fun _ => b) A)
    (cost : g.Dom b 1) :
    g.Sym 4 (rem f) x 1 ((A*b^2) * (1 + ‖x‖)^2) := by
  refine sym_second ?_ cost ?_ ?_
  · intro y
    have hfit : g.Fits 4 (fun y => -y) y (fun _ => b) (fun _ => b) := by
      refine Fits.of_linear (-ContinuousLinearMap.id ℝ ℝ) fun i j => ?_
      change g.Dom (b * -1) b
      exact Dom.of_le (by evt []; price)
    refine Sym.sub ?_ (Sym.const (ha 0).val)
    exact ((Sym.fixed (1/2:ℝ)).smul ((ha y).add ((ha (-y)).comp hfit))).mono
      (Dom.refl.congr_right (Ev.all (one_mul _)))
  · evt []; rw [rem, neg_zero, smul_add, ← add_smul]; norm_num
  · evt []
    rw [pd_real]
    have h := deriv_comp_neg (rem f) 0
    have e : (fun y => rem f (-y)) = rem f := by funext y; simp [rem, add_comm]
    rw [e, neg_zero] at h
    have hz : (2:ℝ) • deriv (rem f) 0 = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp h
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

end OneDim

section Damping

def gauss (x : ℝ) := Real.exp (-x^2)

/-- View Gaussian as smooth function of a compactifying variable. -/
theorem sym_gauss {x : ℋ ℝ} {k : ℕ∞} : g.Sym k gauss x 1 1 := by
  let t (y : ℝ) := (1 + y^2)⁻¹
  let p y := Real.exp 1 * expNegInvGlue y
  have eqn : gauss = fun y => p (t y) := by
    funext y
    unfold p
    rw [gauss, expNegInvGlue, ite_eq_right (not_le.mpr (by unfold t; positivity)),
      ← Real.exp_add]
    congr 1
    simp [t]
  have h : g.Sym k (fun y => 1 + y^2) x 1 (1 + x^2) := by
    refine (Sym.const (Dom.of_le (by evt []; price))).add ?_
    refine ((sym_linear (ContinuousLinearMap.id ℝ ℝ)).pow 2).mono ?_
    exact Dom.of_const (C := 2) (by evt []; price)
  have ht : g.Sym k t x 1 1 :=
    (h.inv Dom.self_norm (by evt []; positivity)).mono (Dom.of_le (by evt []; price))
  rw [eqn]
  exact ht.smooth (fun _ _ => (contDiff_const.mul expNegInvGlue.contDiff).contDiffAt)
    (Safe.of_compact (s := Set.Icc 0 1) isCompact_Icc (by evt []; unfold t; price))

def damp (R x : ℝ) := gauss (R⁻¹ * x)

theorem sym_damp {x R : ℋ ℝ} (hr : Ev (1 ≤ R)) : g.Sym 4 (damp R) x 1 1 := by
  exact sym_gauss.comp (fits_cut hr (ContinuousLinearMap.id _ _))

end Damping

def phase (x : ℝ) := π * x^2

theorem quadratic : Quadratic phase := by
  have h (x) : pd () phase x = 2 * π * x := by
    rw [pd_real]
    refine (((hasDerivAt_id' x).pow 2).const_mul π).deriv.trans ?_
    ring
  refine ⟨by unfold phase; fun_prop,
    fun _ => ⟨(2 * π) • ContinuousLinearMap.id _ _, funext h⟩, fun x => ?_⟩
  refine le_trans ?_ (norm_le_pi_norm (grd phase x) ())
  rw [grd, h]
  price only [Real.two_le_pi]

section Kernel

def kernel (R x : ℝ) := cis (phase x) * (damp R x : ℂ)
def z (R : ℝ) : ℂ := ↑(R⁻¹^2 : ℝ) - Complex.I * π

theorem z_pos {R : ℝ} (hr : 0 < R) : 0 < (z R).re := by
  unfold z
  rw [Complex.sub_re, Complex.ofReal_re, Complex.mul_re]
  simpa using sq_pos_of_pos (inv_pos.mpr hr)

theorem kernel_eq (R : ℝ) :
    kernel R = (fun x : ℝ => Complex.exp (-z R * (x:ℂ)^2)) := by
  funext x
  unfold kernel cis phase damp gauss z
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem int_kernel {R : ℝ} (hr : 0 < R) : Integrable (kernel R) := by
  rw [kernel_eq]
  exact integrable_cexp_neg_mul_sq (z_pos hr)

theorem lim_kernel :
    Tendsto (fun R => ∫ x, kernel R x) atTop (𝓝 (cis (π/4))) := by
  have hz : Tendsto z atTop (𝓝 (-(Complex.I * π))) := by
    unfold z
    simpa using (((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).ofReal.sub_const (Complex.I * π))
  have h : Tendsto (fun R => (π:ℂ) / z R) atTop (𝓝 Complex.I) := by
    have hne : -(Complex.I * π) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero (by exact_mod_cast Real.pi_ne_zero))
    rw [show Complex.I = π / -(Complex.I * π) by
      rw [eq_div_iff hne, mul_neg, ← mul_assoc, Complex.I_mul_I]; ring]
    exact tendsto_const_nhds.div hz hne
  rw [show cis (π/4) = Complex.I ^ (1/2:ℂ) by
    rw [cis, Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I]
    congr 1; push_cast; ring]
  refine (h.cpow tendsto_const_nhds (by simp [Complex.slitPlane])).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  rw [kernel_eq, integral_gaussian_complex (z_pos hR)]

theorem kernel_le (R x : ℝ) : ‖kernel R x‖ ≤ 1 := by
  rw [kernel, norm_mul, norm_cis, one_mul, Complex.norm_real, damp, gauss]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; price

variable [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℝ → F}

theorem int_mod (h : Integrable f) (R : ℝ) : Integrable (fun x => kernel R x • f x) :=
  h.bdd_smul 1 (by rw [kernel_eq]; fun_prop) (Eventually.of_forall (kernel_le R))

theorem lim_mod (h : Integrable f) :
    Tendsto (fun R => ∫ x, kernel R x • f x) atTop (𝓝 (osc phase f)) := by
  unfold osc
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun R => (int_mod h R).aestronglyMeasurable)
    (Eventually.of_forall fun R => Eventually.of_forall fun x => ?_)
    h.norm (Eventually.of_forall fun x => ?_)
  · rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (kernel_le _ _)
  · have hd : Tendsto (fun R => damp R x) atTop (𝓝 1) := by
      unfold damp gauss
      simpa using (((tendsto_inv_atTop_zero.mul_const x).pow 2).neg.rexp)
    apply Tendsto.smul _ tendsto_const_nhds
    unfold kernel
    simpa using hd.ofReal.const_mul (cis (phase x))

theorem rem_integral [CompleteSpace F] (h : Integrable f) (R : ℝ) (hr : 0 < R) :
    Integrable (fun x => kernel R x • rem f x) ∧
    (∫ x, kernel R x • rem f x) =
      (∫ x, kernel R x • f x) - (∫ x, kernel R x) • f 0 := by
  let a (x) := kernel R x • f x
  have eqn (x) : kernel R x • rem f x =
      (1/2:ℝ) • (a x + a (-x)) - kernel R x • f 0 := by
    have he : kernel R (-x) = kernel R x := by rw [kernel_eq]; simp
    unfold a
    rw [rem, smul_sub, smul_comm (kernel R x), smul_add, he]
  have ha : Integrable a := int_mod h R
  have ia : Integrable (fun x => (1/2:ℝ) • (a x + a (-x))) :=
    (ha.add ha.comp_neg).smul _
  have ib := (int_kernel hr).smul_const (f 0)
  simp_rw [eqn]
  refine ⟨ia.sub ib, ?_⟩
  rw [integral_sub ia ib, integral_smul_const, integral_smul,
    integral_add ha ha.comp_neg, integral_neg_eq_self a volume, smul_add, ← add_smul]
  unfold a; norm_num

end Kernel

variable [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem dom_normalized {f : ℋ (ℝ → F)} {A b : ℋ ℝ} (cost : g.Dom b 1)
    (int : Ev (Integrable f)) (amp : ∀ x : ℋ ℝ, g.Sym 4 f x (fun _ => b) A) :
    g.Dom (osc phase f - cis (π/4) • f 0) (A*b^2) := by
  let T : ℋ (ℝ → F) := fun R => ∫ x, kernel R x • rem f x
  refine dom_lim (b := T) ?_ fun R hr => ?_
  · evt [int]
    refine ((lim_mod int).sub (lim_kernel.smul tendsto_const_nhds)).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
    exact (rem_integral int R hr).2.symm
  let a : ℋ (ℝ → ℝ → F) := fun S x => cut S x • damp R x • rem f x
  refine dom_lim (b := fun S => osc phase (a S)) ?_ fun S hs => ?_
  · evt [int, hr]
    refine (cut_integral (rem_integral int R (zero_lt_one.trans_le hr)).1 continuous_id).congr ?_
    intro S
    unfold osc
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    unfold a kernel
    dsimp only [id]
    rw [mul_smul, Complex.coe_smul, smul_comm]
  · refine quadratic.dom 2 2 (by simp) ?_ fun x => ?_
    · evt [hs]
      exact (cp_cut (zero_lt_one.trans_le hs).ne').smul_right
    · exact ((sym_cut hs (ContinuousLinearMap.id _ _)).smul
        ((sym_damp hr).smul (sym_rem amp cost))).mono (Dom.refl.congr_right (by evt []; simp))

end Elliptic
end Chirp

-- end internal

section

open Chirp.Elliptic -- internal

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {g : Gauge}

/-- One-dimensional quadratic phase, leading term. -/
public theorem dom_quad [CompleteSpace F] {f : ℋ (ℝ → F)} {A B m : ℋ ℝ}
    (pos : Ev (0 < m)) (cost : g.Dom B (Real.sqrt m))
    (int : Ev (Integrable f))
    (amp : ∀ x : ℋ ℝ, g.Sym 4 f x (fun _ => B) A) :
    g.Dom (osc (fun x => Real.pi * m * x ^ 2) f -
      (cis (Real.pi/4) / ↑(Real.sqrt m)) • f 0)
      (A / Real.sqrt m * (B / Real.sqrt m)^2) := /-impl-/ by
  let L : ℋ ℝ := Real.sqrt m
  have hl : Ev (0 < L) := pos.mono fun h => Real.sqrt_pos.mpr h
  let f' : ℋ (ℝ → F) := fun x => f (L⁻¹ * x)
  have hi : Ev (Integrable f') := by
    evt [int, hl]
    exact int.comp_smul (inv_ne_zero hl.ne')
  have ha (x : ℋ ℝ) : g.Sym 4 f' x (fun _ => B/L) A := by
    refine (amp (L⁻¹ * x)).comp (Fits.of_linear (L⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_)
    intro i j
    change g.Dom (B * (L⁻¹ * 1)) (B/L)
    exact Dom.refl.congr_right (by evt []; simp [div_eq_mul_inv])
  have hc : g.Dom (B/L) 1 := by
    simp only [div_eq_mul_inv]
    exact (cost.mul_right L⁻¹).congr_right (by evt [hl]; exact mul_inv_cancel₀ hl.ne')
  have res := dom_normalized hc hi ha
  have hd := (Dom.refl (a := L⁻¹)).smul res
  refine (hd.congr_right (by evt []; unfold L; ring)).congr ?_
  evt [hl, pos]
  let ψ := fun x => π * m * x^2
  have hsc : osc phase f' = L • osc ψ f := by
    have hp (x) : phase x = ψ (L⁻¹ * x) := by
      unfold phase ψ
      rw [← show L^2 = m from Real.sq_sqrt pos.le]
      field_simp
    unfold osc
    simp_rw [hp]
    exact (Measure.integral_comp_inv_smul_of_nonneg volume
      (fun x => cis (ψ x) • f x) hl.le).trans (by simp)
  have hz : f' 0 = f 0 := by simp [f']
  rw [hsc, hz, smul_sub, inv_smul_smul₀ hl.ne', smul_comm L⁻¹, ← Complex.coe_smul L⁻¹,
    ← mul_smul, Complex.ofReal_inv, ← div_eq_mul_inv]

end

-- begin internal

/-!
### Mixed

In rescaled variables at scale `b = 1/√L`, with cutoff on first
variable only (scale R), dilate the first argument of the amplitude
by t. `T` is the resulting integral.

* `deriv_T`: a t derivative passes to `i b^2 ∂y ∂x` on the amplitude
  by IBP.
* `dom_err`: bound Taylor remainder by MVT and `dom_T`, uniformly
  in cutoff scale.
* `lim_err`: remove cutoff, using Fourier inversion to evaluate the
  Taylor jet at t=0.
-/

namespace Chirp.Mixed

abbrev P := ℝ × ℝ
abbrev Ix := Unit ⊕ Unit
def X : Ix := .inl ()
def Y : Ix := .inr ()
def φ (p : P) := p.1 * p.2
def K (p : P) := cis (φ p)

section Phase

theorem grad (p) : pd X φ p = p.2 ∧ pd Y φ p = p.1 := by
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  let M := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h i : pd i φ p = L (axis P i) * p.2 + p.1 * M (axis P i) := by
    change pd i (fun p => L p * M p) p = _
    rw [pd_mul i L.differentiableAt M.differentiableAt, pd, pd, L.fderiv, M.fderiv]
    rfl
  rw [h, h]
  change 1 * p.2 + p.1 * 0 = p.2 ∧ 0 * p.2 + p.1 * 1 = p.1
  simp

theorem quad : Quadratic φ := by
  refine ⟨by unfold φ; fun_prop, ?_, fun p => max_le ?_ ?_⟩
  · rintro (_|_)
    · exact ⟨ContinuousLinearMap.snd .., funext fun p => (grad p).1⟩
    · exact ⟨ContinuousLinearMap.fst .., funext fun p => (grad p).2⟩
  · rw [← (grad p).2]; exact norm_le_pi_norm (grd φ p) Y
  · rw [← (grad p).1]; exact norm_le_pi_norm (grd φ p) X

theorem k_smooth : ContDiff ℝ ∞ K :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp quad.smooth)).cexp

open Complex in
theorem ibp {a : P → ℂ} (ca : ContDiff ℝ 1 a) (cp : HasCompactSupport a) :
    (∫ p, K p * (p.1 * a p)) = I * ∫ p, K p * pd Y a p := by
  rw [← integral_const_mul]
  have reg : ContDiff ℝ 1 φ := quad.smooth.of_le (by decide)
  refine (Impl.osc_defect cp (fun _ _ => ca.contDiffAt) (fun _ _ => reg.contDiffAt)
    Y (fun p => p.1 * a p)).symm.trans ?_
  unfold osc
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [Impl.defect, (grad p).2, real_smul, add_sub_cancel]
  exact mul_left_comm _ _ _

end Phase

/-- Differentiate a compactly supported integral. -/
theorem integral_deriv {f g : ℝ → P → ℂ} {s : Set P}
    (hf : ∀ t, Integrable (f t)) (hg : Continuous (Function.uncurry g))
    (hs : IsCompact s) (supp : ∀ t, Function.support (g t) ⊆ s)
    (hd : ∀ t p, HasDerivAt (fun u => f u p) (g t p) t) (t : ℝ) :
    HasDerivAt (fun u => ∫ p, f u p) (∫ p, g t p) t := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod hs).exists_bound_of_continuousOn hg.continuousOn
  have hi : Integrable (s.indicator (fun _ => C)) :=
    (integrable_indicator_iff hs.measurableSet).mpr
      (integrableOn_const (hs := hs.measure_lt_top.ne))
  have hc : Continuous (g t) := hg.comp (continuous_const.prodMk continuous_id)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun u => (hf u).aestronglyMeasurable) (hf t)
    hc.aestronglyMeasurable ?_ hi (Eventually.of_forall fun p u _ => hd u p)).2
  refine Eventually.of_forall fun p u hu => ?_
  by_cases hp : p ∈ s
  · rw [Set.indicator_of_mem hp]
    exact hC (u, p) ⟨hu, hp⟩
  · have : g u p = 0 := by_contra fun h => hp (supp u h)
    rw [this, norm_zero, Set.indicator_of_notMem hp]

def dil (b t : ℝ) : P →L[ℝ] P :=
  ((t*b) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Amplitude with first argument dilated. -/
def amp (R b : ℝ) (f : P → ℂ) (t : ℝ) (p : P) :=
  cut R p.1 • f (dil b t p)

/-- Cutoff integral in the rescaled variables. At `t = 1`, this tends
to the desired (normalized) integral. -/
def T (R b : ℝ) (f : P → ℂ) (t : ℝ) :=
  ∫ p, K p * amp R b f t p

section Amp

variable {f : P → ℂ} {R b : ℝ}

theorem amp_support (hf : HasCompactSupport f) (hr : R ≠ 0) (hb : b ≠ 0) :
    ∃ s, IsCompact s ∧ ∀ t, Function.support (amp R b f t) ⊆ s := by
  let g (p : P) := b⁻¹ * p.2
  refine ⟨tsupport (cut R) ×ˢ (g '' tsupport f),
    (cp_cut hr).prod (hf.image (continuous_const.mul continuous_snd)), fun t p hp => ?_⟩
  obtain ⟨hp₁, hp₂⟩ : cut R p.1 ≠ 0 ∧ f (dil b t p) ≠ 0 :=
    ⟨fun h => hp (by rw [amp, h, zero_smul]), fun h => hp (by rw [amp, h, smul_zero])⟩
  exact ⟨subset_tsupport _ hp₁, _, subset_tsupport _ hp₂, inv_mul_cancel_left₀ hb _⟩

theorem amp_cp (hf : HasCompactSupport f) (hr : R ≠ 0) (hb : b ≠ 0) (t) :
    HasCompactSupport (amp R b f t) := by
  obtain ⟨s, hs, h⟩ := amp_support hf hr hb
  exact hs.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (h t) hs.isClosed)

theorem amp_cont (hc : Continuous f) : Continuous (Function.uncurry (amp R b f)) := by
  change Continuous (fun z : ℝ × P =>
    cut R z.2.1 • f (z.1 * b * z.2.1, b * z.2.2))
  exact ((cd_cut _).continuous.comp (by fun_prop)).smul (hc.comp (by fun_prop))

theorem amp_cd (hc : ContDiff ℝ 1 f) (t : ℝ) : ContDiff ℝ 1 (amp R b f t) :=
  (((cd_cut _).of_le (by decide)).comp contDiff_fst).smul (hc.comp (dil b t).contDiff)

theorem amp_int (hc : Continuous f) (hf : HasCompactSupport f)
    (hr : R ≠ 0) (hb : b ≠ 0) (t : ℝ) :
    Integrable (fun p => K p * amp R b f t p) := by
  have ca : Continuous (amp R b f t) :=
    (amp_cont hc).comp (continuous_const.prodMk continuous_id)
  exact (k_smooth.continuous.mul ca).integrable_of_hasCompactSupport (amp_cp hf hr hb t).mul_left

theorem amp_pd (hc : Differentiable ℝ f) (t : ℝ) (p : P) :
    pd Y (amp R b f t) p = b * amp R b (pd Y f) t p := by
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ
  let L := dil b t
  have hcut := (cd_cut R).differentiable (by decide)
  have hF : pd Y F p = 0 := by rw [pd, F.fderiv]; rfl
  have hL : pd Y L p = b • axis P Y := by
    rw [pd, L.fderiv]
    ext
    · change t*b*0 = b*0; ring
    · rfl
  change pd Y (fun z => cut R (F z) • f (L z)) p =
    b * (cut R (F p) • pd Y f (L p))
  have da : DifferentiableAt ℝ (fun z => cut R (F z)) p := (hcut _).comp p F.differentiableAt
  have dc : DifferentiableAt ℝ (fun z => f (L z)) p := (hc _).comp p L.differentiableAt
  rw [pd_smul Y da dc,
    pd_chain Y (hcut _) F.differentiableAt, pd_chain Y (hc _) L.differentiableAt,
    hF, hL, map_zero, map_smul, zero_smul, zero_add, smul_comm, Complex.real_smul]
  rfl

theorem amp_dt (hc : Differentiable ℝ f) (t : ℝ) (p : P) :
    HasDerivAt (fun u => K p * amp R b f u p)
      (b * (K p * (p.1 * amp R b (pd X f) t p))) t := by
  have hd : HasDerivAt (fun u => dil b u p) ((b*p.1) • axis P X) t := by
    have eqn : (b*p.1) • axis P X = (b*p.1, 0) := by
      change (b*p.1*1, b*p.1*0) = _
      simp
    rw [eqn]
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
    simpa using ((hasDerivAt_id' t).mul_const b).mul_const p.1
  have h := (hc _).hasFDerivAt.comp_hasDerivAt t hd
  rw [map_smul] at h
  have hy := ((h.const_smul (cut R p.1)).const_mul (K p))
  unfold amp pd
  refine hy.congr_deriv ?_
  simp only [Complex.real_smul, Complex.ofReal_mul]
  ring

end Amp

def D (f : P → ℂ) := pd Y (pd X f)
def coeff (b : ℝ) := Complex.I * (b : ℂ)^2

theorem deriv_T {R b : ℝ} {f : P → ℂ}
    (hc : ∀ p, CAt 2 f p) (hf : HasCompactSupport f) (hr : R ≠ 0) (hb : b ≠ 0)
    (t : ℝ) :
    HasDerivAt (T R b f) (coeff b * T R b (D f) t) t := by
  have cd : Differentiable ℝ f := fun p => (hc p).diff (by decide)
  let a := pd X f
  have ca : ContDiff ℝ 1 a :=
    contDiff_iff_contDiffAt.mpr fun p => (hc p).pd X (l := 1) le_rfl
  have cp : HasCompactSupport a := cp_pds hf [X]
  obtain ⟨s, hs, ha⟩ := amp_support cp hr hb
  let g := fun u p => (b:ℂ) * (K p * (p.1 * amp R b a u p))
  have cg : Continuous (Function.uncurry g) :=
    continuous_const.mul ((k_smooth.continuous.comp continuous_snd).mul
      ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).mul
        (amp_cont ca.continuous)))
  have sg (u) : Function.support (g u) ⊆ s := by
    intro p hp
    exact ha u (show amp R b a u p ≠ 0 from fun e => hp (by simp [g, e]))
  refine (integral_deriv (amp_int cd.continuous hf hr hb) cg hs sg (amp_dt cd) t).congr_deriv ?_
  unfold g
  rw [integral_const_mul, ibp (amp_cd ca t) (amp_cp cp hr hb t)]
  have e (p) : K p * pd Y (amp R b a t) p = b * (K p * amp R b (D f) t p) := by
    rw [amp_pd (ca.differentiable (by decide)), mul_left_comm]
    rfl
  simp_rw [e]
  rw [integral_const_mul]
  unfold coeff T
  ring

def mon (R b : ℝ) (f : P → ℂ) (j : ℕ) (t : ℝ) :=
  (t:ℂ)^j * (coeff b ^ j / j.factorial * T R b (D^[j] f) 0)

def err (R b : ℝ) (f : P → ℂ) (n : ℕ) (t : ℝ) :=
  T R b f t - ∑ j ∈ Finset.range n, mon R b f j t

theorem err_zero (R b : ℝ) (f : P → ℂ) (n : ℕ) :
    err R b f (n+1) 0 = 0 := by simp [err, Finset.sum_range_succ', mon]

theorem err_deriv {R b : ℝ} {f : P → ℂ} (n : ℕ)
    (hc : ∀ p, CAt 2 f p) (hf : HasCompactSupport f) (hr : R ≠ 0) (hb : b ≠ 0)
    (t : ℝ) :
    HasDerivAt (err R b f (n+1)) (coeff b * err R b (D f) n t) t := by
  have hm (j) : HasDerivAt (mon R b f (j+1)) (coeff b * mon R b (D f) j t) t := by
    unfold mon
    refine (((hasDerivAt_id' t).ofReal_comp.pow _).mul_const _).congr_deriv ?_
    rw [Function.iterate_succ_apply, Nat.factorial_succ, Nat.add_sub_cancel, pow_succ]
    push_cast
    have h : (j:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    rw [mul_one, mul_comm _ ((t:ℂ)^j), mul_assoc, ← mul_assoc ((j:ℂ)+1),
      ← mul_div_assoc, mul_div_mul_left _ _ h]
    ring
  have hs := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.range n) => hm j
  have hz : HasDerivAt (mon R b f 0) 0 t := by
    unfold mon; simp only [pow_zero]; exact hasDerivAt_const ..
  unfold err
  simp_rw [Finset.sum_range_succ']
  rw [mul_sub, Finset.mul_sum]
  refine (deriv_T hc hf hr hb t).sub ((hs.add hz).congr_deriv (add_zero _))

section Estimate

variable {g : Gauge} {R b A B t : ℋ ℝ}

theorem fits_dil {p : ℋ P} (cost : g.Dom (B*b) 1) (ht : Ev (|t| ≤ 1)) :
    g.Fits ⊤ (fun p => dil b t p) p 1 (fun _ => B) := by
  refine Fits.of_linear (dil b t) ?_
  rintro (_|_) (_|_)
  · change g.Dom (B * (t*b*1)) 1
    exact cost.mono_left (by evt [ht]; price +logs only [ht])
  · change g.Dom (B * (b*0)) 1
    simpa using (Dom.zero (G := g) (a := 1))
  · change g.Dom (B * (t*b*0)) 1
    simpa using (Dom.zero (G := g) (a := 1))
  · change g.Dom (B * (b*1)) 1
    simpa using cost

structure Global (g : Gauge) (f : ℋ (P → ℂ)) (B A : ℋ ℝ) : Prop where
  cp : Ev (HasCompactSupport f)
  sym (p : ℋ P) : g.Sym ⊤ f p (fun _ => B) A

variable {f : ℋ (P → ℂ)}

theorem Global.cd (h : Global g f B A) (k : ℕ) :
    Ev (∀ p, CAt k f p) :=
  Ev.forall_iff.mpr fun p => (h.sym p).uc k le_top

theorem Global.diff (h : Global g f B A) : Global g (D f) B (A*B*B) :=
  ⟨h.cp.mono (fun z => cp_pds z [Y, X]),
    fun p => ((h.sym p).pd X (l := ⊤) le_top).pd Y le_top⟩

theorem dom_T (h : Global g f B A)
    (hr : Ev (1 ≤ R)) (hb : Ev (b ≠ 0))
    (cost : g.Dom (B*b) 1) (ht : Ev (|t| ≤ 1)) :
    g.Dom (T R b f t) A := by
  change g.Dom (osc φ (amp R b f t)) A
  refine quad.dom 0 3 (by simp [P]) ?_ (fun p => ?_)
  · evt [h.cp, hr, hb] with cp hr hb
    exact amp_cp cp (zero_lt_one.trans_le hr).ne' hb _
  · exact (((sym_cut hr (ContinuousLinearMap.fst ℝ ℝ ℝ)).smul
      ((h.sym _).comp (fits_dil cost ht))).lower le_top).mono
        (Dom.refl.congr_right (by evt []; simp))

theorem dom_err (n : ℕ) (h : Global g f B A)
    (hr : Ev (1 ≤ R)) (hb : Ev (b ≠ 0)) (cost : g.Dom (B*b) 1)
    (ht : Ev (|t| ≤ 1)) :
    g.Dom (err R b f n t) (A * (B^2*b^2)^n) := by
  induction n generalizing f A t with
  | zero => simpa [err] using dom_T h hr hb cost ht
  | succ n ih =>
    have hd : Ev (∀ u, HasDerivAt (err R b f (n+1)) (coeff b * err R b (D f) n u) u) := by
      evt [h.cd 2, h.cp, hr, hb] with cd cp hr hb
      exact err_deriv n cd cp (zero_lt_one.trans_le hr).ne' hb
    have hc : g.Dom (coeff b) (b^2) := Dom.of_le (by evt []; simp [coeff])
    refine (dom_mvt (A := A * (B^2*b^2)^(n+1))
      (hd.mono fun z u => (z u).differentiableAt) (Ev.all (err_zero ..)) ?_).mono ?_
    · intro u hu
      have he := ih h.diff (by evt [hu, ht]; exact hu.trans ht)
      refine ((hc.mul he).congr ?_).congr_right (by evt []; ring)
      evt [hd]
      rw [pd_real, (hd u).deriv]
    · evt [ht]
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) ht

end Estimate

section Initialization
open SchwartzMap
open scoped FourierTransform

def bump : 𝓢(ℝ, ℂ) :=
  (χ.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp χ.contDiff)

def kernel : ℝ → ℂ := (𝓕⁻ bump : 𝓢(ℝ, ℂ))

theorem int_kernel : Integrable kernel := SchwartzMap.integrable _

theorem kernel_mass : (∫ y, kernel y) = 1 := by
  calc
    _ = 𝓕 kernel 0 := by simp [Real.fourier_eq']
    _ = bump 0 := by rw [kernel, ← fourier_coe, FourierTransform.fourier_fourierInv_eq]
    _ = 1 := by
      change (χ 0 : ℂ) = 1
      rw [χ.one_of_mem_closedBall (by simp [χ]), Complex.ofReal_one]

theorem kernel_formula (y : ℝ) :
    kernel y = ∫ x, cis (2*π*x*y) * χ x := by
  rw [kernel, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [cis]
  rw [show 2 * π * inner ℝ x y = 2 * π * x * y by simp [mul_assoc, mul_comm, mul_left_comm],
    mul_comm _ Complex.I]
  rfl

theorem scale (f : ℝ → ℂ) (s : ℝ) (hs : 0 < s) :
    (∫ x, f x) = s * ∫ x, f (s * x) := by
  rw [← Complex.real_smul]
  change _ = s • ∫ x, f (s • x)
  rw [Measure.integral_comp_smul_of_nonneg volume f s (hR := hs.le)]
  simp [hs.ne']

theorem scale_two {f : P → ℂ} (hf : Integrable f) (R : ℝ) (hr : 0 < R) :
    (∫ p, f p) = (2*π : ℂ) * ∫ y, ∫ x, f (R*x, (2*π/R)*y) := by
  rw [MeasureTheory.Measure.volume_eq_prod, integral_prod_symm _ hf,
    scale _ (2*π/R) (by positivity)]
  have hx (y : ℝ) := scale (fun x => f (x, (2*π/R)*y)) R hr
  simp_rw [hx]
  rw [integral_const_mul, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hr.ne']
  push_cast
  rfl

/-- Set `x = R x'`, `y = 2π y' / R` and integrate first in `x'`.
This gives the inverse Fourier transform `kernel y'` of our fixed
bump. Let `R → ∞`, using `kernel` integrable with mass 1. -/
theorem lim_T_zero {f : P → ℂ} {b : ℝ}
    (hc : Continuous f) (hf : HasCompactSupport f) (hb : b ≠ 0) :
    Tendsto (fun R => T R b f 0) atTop (𝓝 (2*π * f 0)) := by
  obtain ⟨C, hC⟩ := hf.exists_bound_of_continuous hc
  have h : Tendsto (fun R => ∫ y, kernel y * f (0, b*((2*π/R)*y))) atTop
      (𝓝 (∫ y, kernel y * f 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖kernel y‖ * C)
      (Eventually.of_forall fun R =>
        int_kernel.aestronglyMeasurable.mul ((hc.comp ?_).aestronglyMeasurable))
      (Eventually.of_forall fun R => Eventually.of_forall fun y => ?_)
      (int_kernel.norm.mul_const _) (Eventually.of_forall fun y => ?_)
    · exact continuous_const.prodMk (continuous_const.mul (continuous_const.mul continuous_id))
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    · exact tendsto_const_nhds.mul ((hc.tendsto 0).comp
        (tendsto_const_nhds.prodMk_nhds (by
          simpa using (((tendsto_const_nhds (x := 2*π)).div_atTop tendsto_id).mul_const y).const_mul b)))
  rw [integral_mul_const, kernel_mass, one_mul] at h
  refine (h.const_mul _).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  rw [T, scale_two (amp_int hc hf hr.ne' hb _) R hr]
  congr 2
  funext y
  rw [kernel_formula, ← integral_mul_const]
  congr 1
  funext x
  have ed (p : P) : dil b 0 p = (0, b*p.2) := by
    change (0*b*p.1, b*p.2) = _
    simp
  rw [amp, ed, K, φ, cut]
  dsimp only
  rw [show R*x * (2*π/R*y) = 2*π*x*y by field_simp, inv_mul_cancel_left₀ hr.ne',
    Complex.real_smul, mul_assoc]

end Initialization

def raw (L : ℝ) (f : P → ℂ) :=
  L * (∫ s, ∫ t, cis (L * s * t) * f (s, t))

theorem lim_T_one {L : ℝ} {f : P → ℂ}
    (hc : Continuous f) (hf : HasCompactSupport f) (hl : 0 < L) :
    Tendsto (fun R => T R (Real.sqrt L)⁻¹ f 1) atTop (𝓝 (raw L f)) := by
  let b := (Real.sqrt L)⁻¹
  let g (p : P) := cis (L * p.1 * p.2) * f p
  have c : Continuous g := by unfold g cis; fun_prop
  have i : Integrable g := c.integrable_of_hasCompactSupport hf.mul_left
  have ib := i.comp_smul (show b ≠ 0 by unfold b; positivity)
  have e : (∫ p : P, g (b • p)) = raw L f := by
    unfold b
    rw [Measure.integral_comp_inv_smul_of_nonneg _ _ (Real.sqrt_nonneg _),
      show Module.finrank ℝ P = 2 by simp [P],
      Real.sq_sqrt hl.le, Measure.volume_eq_prod, integral_prod g i, Complex.real_smul]
    rfl
  rw [← e]
  refine (cut_integral ib continuous_fst).congr fun R => ?_
  rw [T]
  congr 1
  funext p
  have ed : dil b 1 p = b • p := by
    change (1*b*p.1, b*p.2) = (b*p.1, b*p.2)
    rw [one_mul]
  have ep : L * (b • p).1 * (b • p).2 = φ p := by
    change L * (b*p.1) * (b*p.2) = p.1 * p.2
    unfold b; field_simp; rw [Real.sq_sqrt hl.le]
  unfold g
  rw [ep, K, amp, ed, mul_smul_comm]

def word (n : ℕ) := List.replicate n X ++ List.replicate n Y

theorem iterate_D (n : ℕ) :
    ∃ w, List.Perm w (word n) ∧ ∀ f, D^[n] f = pds w f := by
  induction n with
  | zero => exact ⟨[], .refl _, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨w, hp, hw⟩ := ih
    refine ⟨Y::X::w, ?_, ?_⟩
    · refine ((hp.cons X).cons Y).trans ?_
      simp only [word, List.replicate_succ, List.cons_append]
      exact (.trans (.swap ..) (.cons _ List.perm_middle.symm))
    · intro f
      rw [Function.iterate_succ_apply', hw]
      rfl

theorem lim_err (n : ℕ) {f : P → ℂ} {L : ℝ}
    (hc : ∀ p, CAt (↑(n+n : ℕ)) f p) (hf : HasCompactSupport f) (hl : 0 < L) :
    Tendsto (fun R => err R (Real.sqrt L)⁻¹ f n 1) atTop
      (𝓝 (raw L f - (2*π : ℂ) * ∑ j ∈ Finset.range n,
        (Complex.I / L)^j / j.factorial * pds (word j) f 0)) := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun p => (hc p).continuousAt
  rw [Finset.mul_sum]
  refine (lim_T_one cf hf hl).sub (tendsto_finsetSum _ fun j hj => ?_)
  let b := (Real.sqrt L)⁻¹
  have c : coeff b = Complex.I / L := by
    rw [coeff, ← Complex.ofReal_pow]
    unfold b
    rw [inv_pow, Real.sq_sqrt hl.le, Complex.ofReal_inv, div_eq_mul_inv]
  obtain ⟨w, hp, hw⟩ := iterate_D j
  have hwlen : (w.length : ℕ∞) ≤ ↑(n+n : ℕ) := by
    rw [hp.length_eq]
    simp only [word, List.length_append, List.length_replicate]
    exact_mod_cast add_le_add (Finset.mem_range.mp hj).le (Finset.mem_range.mp hj).le
  have cj : Continuous (pds w f) := continuous_iff_continuousAt.mpr fun p =>
    ((hc p).pds w (l := 0) (by rwa [zero_add])).continuousAt
  have ht := lim_T_zero cj (cp_pds hf w) (show b ≠ 0 by unfold b; positivity)
  rw [mul_left_comm (2*_), ← c, ← pds_perm hp ((hc 0).lower hwlen)]
  simp only [mon, Complex.ofReal_one, one_pow, one_mul, hw]
  exact ht.const_mul _

end Chirp.Mixed

open Chirp Chirp.Mixed

-- end internal

variable {g : Gauge}

/-- Full expansion for mixed quadratic phase in two variables. -/
public theorem dom_mixed (n : ℕ) {f : ℋ (ℝ × ℝ → ℂ)} {A B L : ℋ ℝ}
    (pos : Ev (0 < L)) (cost : g.Dom B (Real.sqrt L))
    (cp : Ev (HasCompactSupport f))
    (amp : ∀ x : ℋ (ℝ × ℝ), g.Sym ⊤ f x (fun _ => B) A) :
    g.Dom (↑L * (∫ s, ∫ t, cis (L * s * t) * f (s, t)) -
      (2 * Real.pi : ℂ) * ∑ j ∈ Finset.range n, (Complex.I / (L:ℂ)) ^ j / j.factorial *
        pds (List.replicate j (.inl ()) ++ List.replicate j (.inr ())) f 0)
      (A * (B^2 / L)^n) := /-impl-/ by
  have h : Global g f B A := ⟨cp, amp⟩
  let b : ℋ ℝ := (Real.sqrt L)⁻¹
  have hb : Ev (b ≠ 0) := by evt [pos]; unfold b; positivity
  have hc : g.Dom (B*b) 1 := by
    refine (cost.mul_right b).congr_right ?_
    evt [pos]; unfold b
    exact mul_inv_cancel₀ (by positivity)
  refine dom_lim (b := fun R => err R b f n 1) ?_ fun R hr => ?_
  · evt [h.cd (n+n), cp, pos] with cd cp pos
    exact lim_err n cd cp pos
  · refine (dom_err n h hr hb hc (Ev.all (by simp))).congr_right ?_
    evt [pos]; unfold b
    rw [inv_pow, Real.sq_sqrt pos.le, div_eq_mul_inv]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SP
