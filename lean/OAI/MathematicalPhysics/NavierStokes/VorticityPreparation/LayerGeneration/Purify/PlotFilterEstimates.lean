module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.LPStatement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Basics
import OAI.Analysis.Calculus.JetBounds.Interpolation
import OAI.Analysis.Calculus.JetBounds.Special
import OAI.Analysis.Calculus.JetBounds.Integral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.ExponentialBounds


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Filter Set Metric _root_.MeasureTheory
open scoped Topology ContDiff FourierTransform Real

namespace VorticityPreparation.LayerGeneration.Purify.LP
open scoped FastNormed FastVector

variable {E : Type} [NormedAddCommGroup E] {p : TierBudgets}

/-! ## Fourier preliminaries -/

section Fourier
variable [NormedSpace ℂ E]

lemma space_eq [R : NormedSpace ℝ E] : R = NormedSpace.complexToReal :=
  NormedSpace.ext <| funext fun _ => funext fun _ => (algebraMap_smul ℂ _ _).symm

lemma ft_eq (f : ℝ → E) (r : ℝ) :
    𝓕 f r = ∫ t, wave (-(2 * π * r)) t • f t := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1; funext t
  rw [wave, mul_comm Complex.I, show -2 * π * t * r = -(2 * π * r) * t by ring]

/-- A smooth test function supported on [-1, 1]. -/
structure SmallSupport (f : ℝ → E) : Prop where
  smooth : ContDiff ℝ ∞ f
  zero : ∀ {t}, t ∉ Icc (-1) 1 → f t = 0

namespace SmallSupport

variable {f : ℝ → E}

lemma deriv_zero (h : SmallSupport f) (j : ℕ) {t : ℝ} (ht : t ∉ Icc (-1) 1) :
    iteratedDeriv j f t = 0 := by
  have he : f =ᶠ[𝓝 t] 0 := (isClosed_Icc.isOpen_compl.eventually_mem ht).mono
    (fun _ hs => h.zero hs)
  simpa using he.iteratedDeriv_eq j

lemma deriv_compact (h : SmallSupport f) (j : ℕ) : HasCompactSupport (iteratedDeriv j f) :=
  .of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun _ ht =>
    by_contra fun hn => ht (h.deriv_zero _ hn)

lemma deriv_integrable (h : SmallSupport f) (j : ℕ) : Integrable (iteratedDeriv j f) :=
  (h.smooth.continuous_iteratedDeriv j
    (WithTop.coe_le_coe.mpr le_top)).integrable_of_hasCompactSupport
    (h.deriv_compact j)

lemma decay (h : SmallSupport f) {C : ℝ} (j : ℕ)
    (hj : ∀ t ∈ Icc (-1) 1, ‖iteratedDeriv j f t‖ ≤ C) (r : ℝ) :
    |r| ^ j * ‖𝓕 f r‖ ≤ C * 2 := by
  calc
    _ ≤ ‖𝓕 (iteratedDeriv j f) r‖ := by
      rw [Real.fourier_iteratedDeriv h.smooth (fun j _ => h.deriv_integrable j) le_top,
        norm_smul, norm_pow]
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat, mul_one,
        Real.norm_eq_abs]
      gcongr
      exact le_mul_of_one_le_left (abs_nonneg r)
        (by rw [abs_of_pos Real.pi_pos]; linarith [Real.two_le_pi])
    _ ≤ _ := by
      rw [ft_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-1) 1)
        (fun t ht => by rw [h.deriv_zero _ ht, smul_zero])]
      rw [show (2 : ℝ) = volume.real (Icc (-1 : ℝ) 1) by norm_num [Measure.real]]
      apply norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
      simpa only [norm_smul, norm_wave, one_mul]

def schwartz (h : SmallSupport f) :=
  (show HasCompactSupport f by simpa using h.deriv_compact 0).toSchwartzMap h.smooth

lemma int (h : SmallSupport f) : Integrable f := h.schwartz.integrable

lemma int_ft (h : SmallSupport f) : Integrable (𝓕 f) := (𝓕 h.schwartz).integrable

lemma smooth_ft (h : SmallSupport f) : ContDiff ℝ ∞ (𝓕 f) := (𝓕 h.schwartz).smooth'

lemma inversion [CompleteSpace E] (h : SmallSupport f) :
    ∫ r, 𝓕 f r = f 0 := by
  simpa [Real.fourierInv_eq_fourier_neg, ft_eq] using
    congrFun (h.smooth.continuous.fourierInv_fourier_eq h.int h.int_ft) 0

end SmallSupport

lemma ft_swap [CompleteSpace E] {f : ℝ → ℂ} {g : ℝ → E}
    (hf : Integrable f) (hg : Integrable g) :
    ∫ t, 𝓕 f t • g t = ∫ r, f r • 𝓕 g r := by
  simp_rw [Real.fourier_real_eq f]
  exact VectorFourier.integral_fourierIntegral_smul_eq_flip (L := LinearMap.mul ℝ ℝ)
    Real.continuous_fourierChar (continuous_fst.mul continuous_snd) hf hg

end Fourier

/-! ## Basic kernel estimates -/

section Kernel
variable {N t : ℝ}

lemma norm_taper (t) : ‖taper t‖ ≤ 1 := by
  simpa [taper, abs_of_nonneg cutBall_nonneg] using
    (cutBall_le_one (x := t) (a := 0) (r := 1 / 16) (R := 1 / 8))

lemma taper_zero (ht : 1 / 8 ≤ |t|) : taper t = 0 := by
  rw [taper, cutBall_zero (by norm_num) (by norm_num) (by simpa using ht)]
  simp

lemma kernel_zero {k} (ht : t ∉ closedBall 0 (1 / 8)) : p.lpKernel k t = 0 := by
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at ht
  simp [TierBudgets.lpKernel, kernel, taper_zero ht.le]

lemma band1_eq [NormedSpace ℂ E] (k) (f : ℝ → E) :
    p.band1 k f = ∫ t, p.lpKernel k t • f t :=
  setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ ht => by rw [kernel_zero ht, zero_smul])

lemma taper_one (ht : |t| ≤ 1 / 16) : taper t = 1 := by
  rw [taper, cutBall_one (by norm_num) (by simpa using ht)]; simp

lemma taper_support : SmallSupport taper where
  smooth := Complex.ofRealCLM.contDiff.comp contDiff_cutBall
  zero ht := taper_zero (le_trans (by norm_num : (1 : ℝ) / 8 ≤ 1)
    (le_of_not_gt fun h => ht (abs_le.mp h.le)))

lemma taper_jet {j : ℕ} {ρ : ℝ} (hρ : ρ ≤ 1 / 131072) :
    JetBoundAt j 2 ρ taper t 36 :=
  JetBoundAt.map_of_le_one Complex.ofRealCLM (Complex.ofRealCLM.opNorm_le_bound
    zero_le_one (fun x => by simp))
    ((jetAt_cutBall (by norm_num) (by norm_num)).shrink (hρ.trans (by norm_num)))

lemma wide_scale (hN : 0 < N) (t : ℝ) :
    wide N t = N • 𝓕 taper (N * t) := by
  have h := Measure.integral_comp_mul_left (fun r =>
    wave (-(2 * π * r)) t * taper (r / N)) N
  simp only [mul_div_cancel_left₀ _ hN.ne', abs_of_pos (inv_pos.mpr hN)] at h
  rw [wide, ft_eq]
  refine (smul_inv_smul₀ hN.ne' _).symm.trans ?_
  rw [← h]
  congr 2; funext r
  rw [smul_eq_mul, wave, wave, show -(2 * π * (N * r)) * t = -(2 * π * (N * t)) * r by ring]

lemma wide_smooth (hN : 0 < N) : ContDiff ℝ ∞ (wide N) := by
  rw [show wide N = _ from funext (wide_scale hN)]
  exact (contDiff_const (c := N)).smul
    (taper_support.smooth_ft.comp (contDiff_const.mul contDiff_id))

/-- An absolute L¹ bound on the kernels: rescale the frequency taper once. -/
def constant : ℝ := ∫ r, ‖𝓕 taper r‖

lemma base {p : TierBudgets} (hp : constant ≤ p.hard) : LPBase p := by
  have hN : 0 < p.lpWidth := by payfund []
  constructor
  · intro k
    exact ((wide_smooth hN).mul taper_support.smooth).mul ((contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id))).cexp)
  intro k
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ ht => by rw [kernel_zero ht, norm_zero])]
  let g t := ‖𝓕 taper t‖
  calc
    _ ≤ ∫ t, p.lpWidth * g (p.lpWidth * t) := by
      apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
        ((taper_support.int_ft.norm.comp_mul_left' hN.ne').const_mul _)
      filter_upwards with t
      simp only [TierBudgets.lpKernel, kernel, wide_scale hN, norm_mul, norm_wave, mul_one,
        norm_smul, Real.norm_eq_abs, abs_of_pos hN]
      exact mul_le_of_le_one_right (by positivity) (norm_taper _)
    _ = constant := by
      rw [integral_const_mul, Measure.integral_comp_mul_left g,
        abs_of_pos (inv_pos.mpr hN), smul_eq_mul, mul_inv_cancel_left₀ hN.ne']; rfl
    _ ≤ _ := hp

end Kernel

/-! ## Fourier tails -/

section Envelopes
variable [NormedSpace ℂ E] {g : ℝ → E}

/-- The type of envelope after cutting off a plot. -/
structure Envelope (p : TierBudgets) (g : ℝ → E) : Prop extends SmallSupport g where
  bound (j : ℕ) : JetBoundOn j 2 (p.κ ^ (-0.986 : ℝ)) g univ (p.tierBudget 300000)

namespace Envelope

lemma of_taper {f : ℝ → E}
    (hf : ∀ j, JetBoundOn j 2 (p.κ ^ (-0.986 : ℝ)) f (Icc (-1) 1) (p.tierBudget 299999)) :
    Envelope p (fun t => taper t • f t) := by
  have H j : JetBoundOn j 2 (p.κ ^ (-0.986 : ℝ))
    (fun t => taper t • f t) univ (p.tierBudget 300000) := by
    intro t _
    rcases le_or_gt |t| 1 with ht | ht
    · exact ((taper_jet (by payfund [])).smul (hf j _ (abs_le.mp ht))).weaken (by payfund [])
    · refine (JetBoundAt.zero.congr ?_).weaken (by payfund [])
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds ht)] with s hs
      rw [taper_zero ((by norm_num : (1 : ℝ) / 8 ≤ 1).trans (le_of_lt hs)), zero_smul]
  refine ⟨⟨?_, ?_⟩, H⟩
  · exact contDiff_infty.mpr fun j => contDiff_iff_contDiffAt.mpr fun t => (H j t trivial).smooth
  · intro t ht; rw [taper_support.zero ht, zero_smul]

lemma decay (hg : Envelope p g) {j : ℕ} (hj : j ≤ p.tierBudget 2) (r : ℝ) :
    |r| ^ j * ‖𝓕 g r‖ ≤ p.tierBudget 300000 * (p.κ ^ (0.987 : ℝ)) ^ j * 2 := by
  have hp : 0 < p.κ ^ (-0.986 : ℝ) := by payfund []
  apply hg.toSmallSupport.decay
  intro t _
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine ((hg.bound j _ trivial).iter_le hp le_rfl).trans ?_
  rw [max_eq_right (by norm_num), Real.rpow_two, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by payfund [])
  calc
    _ ≤ ((j : ℝ) ^ j) ^ 2 / (p.κ ^ (-0.986 : ℝ)) ^ j := by
      gcongr; exact_mod_cast j.factorial_le_pow
    _ ≤ _ := by
      rw [pow_right_comm, ← div_pow]
      exact pow_le_pow_left₀ (by positivity) (by payfund [hj, Nat.cast_nonneg (α := ℝ) j]) _

/-- Tail negligible well within packet width.

Take `n` still so small that the derivative costs per order (including
factorial powers) through `n + 2` are ≪ the tail threshold. On the other
hand, even a factor `e⁻¹` gain per order will already swamp the huge
prefactor. Save two powers to give integrability of the majorant. -/
lemma tail (hg : Envelope p g) {r : ℝ} (hr : p.κ ^ (0.989 : ℝ) ≤ |r|) :
    (1 + |r| ^ 2) * ‖𝓕 g r‖ ≤ p.V ^ (-20 : ℝ) := by
  let n := ⌈p.tierBudget 1⌉₊
  have hj : ((n + 2 : ℕ) : ℝ) ≤ p.tierBudget 2 := by
    push_cast
    payfund [Nat.ceil_lt_add_one (by payfund [] : 0 ≤ p.tierBudget 1)]
  have he : p.tierBudget 300001 ≤ Real.exp 1 ^ n := by
    rw [show p.tierBudget 300001 = Real.exp _ from p.bond_eq 1, ← Real.exp_nat_mul, mul_one]
    exact Real.exp_le_exp.mpr (Nat.le_ceil _)
  have hA : 0 < p.κ ^ (0.987 : ℝ) := by payfund []
  have hr' : 0 < |r| := by payfund [hr]
  have ht := pow_le_pow_left₀ (by positivity)
    (show p.κ ^ (0.987 : ℝ) * Real.exp 1 ≤ |r| by payfund [hr, Real.exp_one_lt_three]) n
  rw [mul_pow] at ht
  have hd := hg.decay hj r
  rw [pow_add, pow_add] at hd
  payfund [hr, hd, ht, he, pow_pos hA n, pow_pos hr' n]

/-- In inversion the multiplier can essentially be treated as constant. -/
lemma test (hg : Envelope p g) [CompleteSpace E]
    {m : ℝ → ℂ} {a : ℂ} (hc : Continuous m) (hm : ∀ r, ‖m r‖ ≤ 1) (ha : ‖a‖ ≤ 1)
    (he : ∀ r, |r| ≤ p.κ ^ (0.989 : ℝ) → m r = a) :
    ‖(∫ r, m r • 𝓕 g r) - a • g 0‖ ≤ p.V ^ (-10 : ℝ) := by
  have h := hg.toSmallSupport
  have hi : Integrable (fun r => m r • 𝓕 g r) :=
    h.int_ft.bdd_smul _ hc.aestronglyMeasurable (.of_forall hm)
  rw [← h.inversion, ← integral_smul,
    ← integral_sub (g := fun r => a • 𝓕 g r) hi (h.int_ft.smul a)]
  calc
    _ ≤ ∫ r : ℝ, (2 * p.V ^ (-20 : ℝ)) * (1 + r ^ 2)⁻¹ := by
      apply norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
      filter_upwards with r
      rw [← sub_smul, norm_smul, ← sq_abs]
      rcases le_total |r| (p.κ ^ (0.989 : ℝ)) with hr | hr
      · rw [he r hr, sub_self, norm_zero]; payfund []
      · payfund [hm r, ha, hg.tail hr]
    _ ≤ _ := by
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
      payfund [Real.pi_le_four, Real.pi_pos]

end Envelope

/-! ## Shifted frequency window -/

def window (p : TierBudgets) (q r : ℝ) : ℂ :=
  taper ((r + q / (2 * π)) / p.lpWidth)

variable {q r : ℝ}

lemma int_window (p : TierBudgets) (q : ℝ) : Integrable (window p q) := by
  have hi := taper_support.int.comp_mul_left' (by payfund [] : p.lpWidth⁻¹ ≠ 0)
  unfold window
  simpa only [div_eq_inv_mul] using hi.comp_add_right (q / (2 * π))

lemma continuous_window (p : TierBudgets) (q : ℝ) : Continuous (window p q) :=
  taper_support.smooth.continuous.comp
    ((continuous_id.add continuous_const).div_const _)

lemma window_near (hq : |q| ≤ p.κ ^ (0.989 : ℝ)) (hr : |r| ≤ p.κ ^ (0.989 : ℝ)) :
    window p q r = 1 := by
  apply taper_one
  payfund [hq, hr, Real.two_le_pi]

lemma window_far (hq : p.κ ^ (0.991 : ℝ) ≤ |q|) (hr : |r| ≤ p.κ ^ (0.989 : ℝ)) :
    window p q r = 0 := by
  have hs := abs_sub (r + q / (2 * π)) r
  rw [add_sub_cancel_left] at hs
  apply taper_zero
  payfund [hq, hr, hs, Real.two_le_pi, Real.pi_le_four]

lemma ft_window (p : TierBudgets) (q t : ℝ) :
    𝓕 (window p q) t = wave q t * wide p.lpWidth t := by
  rw [ft_eq, wide, ← integral_const_mul]
  refine (integral_add_right_eq_self _ (-(q / (2 * π)))).symm.trans ?_
  congr 1; funext r
  rw [window, neg_add_cancel_right, smul_eq_mul, ← mul_assoc]
  rw [← wave_add', wave, wave,
    show -(2 * π * t) * (r + -(q / (2 * π))) = (q + -(2 * π * r)) * t by field_simp; ring]

end Envelopes

/-! ## Rebound -/

section
variable [NormedSpace ℝ E]

lemma jet_int {a ρ C : ℝ} {j : ℕ} {F : ℝ → ℝ → E}
    (ha : 0 < a) (hρ : 0 < ρ)
    (hc : ∀ y, Continuous (fun r => F r y))
    (hj : ∀ r, |r| ≤ a → ∀ y, JetBoundAt j 2 ρ (F r) y C) (t : ℝ) :
    JetBoundAt j 2 ρ (fun y => ∫ r in Icc (-a) a, F r y) t (2 * a * C) := by
  refine (jetOn_integral isOpen_univ hρ (integrable_const C) ?_
    (fun y _ => (hc y).aestronglyMeasurable) t trivial).weaken ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact fun y _ => hj r (abs_le.mpr hr) y
  · simp [Measure.real, two_mul, ENNReal.toReal_ofReal (add_nonneg ha.le ha.le)]

lemma jet_wave {ρ k : ℝ} (hρ : 0 ≤ ρ) (hk : ρ * |k| ≤ 1) (j : ℕ) (t : ℝ) :
    JetBoundAt j 2 ρ (wave k) t 3 := by
  refine (jetAt_wave (.id ℝ ℝ) ?_).weaken Real.exp_one_lt_three.le
  simpa [max_eq_right hρ, mul_comm] using hk

lemma jet_wide (p : TierBudgets) (j : ℕ) (t : ℝ) :
    JetBoundAt j 2 p.κ⁻¹ (wide p.lpWidth) t p.κ := by
  let F r y := wave (-(2 * π * r)) y * taper (r / p.lpWidth)
  have he : wide p.lpWidth =
      fun y => ∫ r in Icc (-p.lpWidth) p.lpWidth, F r y := by
    funext y
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
    intro r hr
    rw [taper_zero, mul_zero]
    have h := le_of_not_gt (fun h => hr (abs_le.mp h.le))
    payfund [h]
  rw [he]
  refine (jet_int (C := 3) (by payfund []) (by payfund []) ?_ ?_ _).weaken (by payfund [])
  · intro y
    exact Continuous.mul (by unfold wave; fun_prop)
      (taper_support.smooth.continuous.comp (continuous_id.div_const _))
  · intro r hr y
    refine ((jet_wave (by payfund []) (by payfund [hr, Real.pi_le_four, Real.pi_pos]) _ _).mul
      (JetBoundAt.const _)).weaken (mul_le_of_le_one_right (by norm_num) (norm_taper _))

/-- Convert crude jets into useful local derivative control. -/
lemma interp_lp (p : TierBudgets) {f : ℝ → E} {d : ℝ}
    (hd : ∀ y, |y| ≤ 1 → ‖f y‖ ≤ d)
    (hj : ∀ j y, |y| ≤ 1 / 2 → JetBoundAt j 2 p.κ⁻¹ f y (p.V ^ 2)) :
    ‖deriv f 0‖ ≤ p.κ ^ (1.05 : ℝ) * d + p.V⁻¹ := by
  have hd' := (norm_nonneg _).trans (hd 0 (by norm_num))
  have hs : ∀ y ∈ Metric.closedBall (0 : ℝ) (2 * p.κ⁻¹), |y| ≤ 1 / 2 := fun y hy =>
    (show |y| ≤ 2 * p.κ⁻¹ by simpa using hy).trans (by payfund [])
  have hi := interp_log (k := 1) (B := d + p.V⁻¹ ^ 2) (v := p.tierBudget 0)
    (fun j y hy => hj j y (hs y hy))
    (by payfund []) (by payfund [])
    (by rw [← p.bond_eq]; payfund [hd'])
    (fun y hy => le_add_of_le_of_nonneg (hd y ((hs y hy).trans (by norm_num))) (sq_nonneg _))
  rw [norm_deriv_eq_norm_fderiv]
  exact (hi.fderiv_le (by payfund []) le_rfl).trans (by payfund [hd'])

end

section
variable [NormedSpace ℂ E]

/-- The crude jet estimate for demodulated output. -/
lemma jet_packet {f : R3 → E} (hf : Continuous f)
    (k : ℝ) {x : R3} {B : E} (hB : ‖B‖ ≤ p.V)
    (hu : ∀ t : ℝ, |t| ≤ 1 → ‖f (x + t • unitVec 0)‖ ≤ p.V)
    (j : ℕ) (t : ℝ) (ht : |t| ≤ 1 / 2) :
    JetBoundAt j 2 p.κ⁻¹ (fun y => wave (-k) y • p.px k f (x + y • unitVec 0) - B)
      t (p.V ^ 2) := by
  let G s := wide p.lpWidth s * taper s
  -- Put all y-dependence in G by a change of variables.
  let F r y := G (r - y) • wave (-k) r • f (x + r • unitVec 0)
  have he : (fun y => wave (-k) y • p.px k f (x + y • unitVec 0))
      =ᶠ[𝓝 t] fun y => ∫ r in Icc (-1) 1, F r y := by
    filter_upwards [continuous_abs.continuousAt.eventually
      (gt_mem_nhds (ht.trans_lt (show (1 : ℝ) / 2 < 3 / 4 by norm_num)))] with y hy
    change |y| < 3 / 4 at hy
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rw [TierBudgets.px, TierBudgets.band, band1_eq, ← integral_smul,
        ← integral_add_left_eq_self (fun r => F r y) y]
      congr 1; funext r
      simp only [F, G, add_sub_cancel_left, add_smul, add_assoc, wave_add,
        TierBudgets.lpKernel, kernel, smul_smul]
      rw [mul_left_comm]
    · intro r hr
      dsimp [F, G]
      rw [taper_zero, mul_zero, zero_smul]
      have h := le_of_not_gt (fun h => hr (abs_le.mp h.le))
      linarith [abs_sub_abs_le_abs_sub r y]
  have hG : Continuous G := ((wide_smooth (by payfund [])).mul taper_support.smooth).continuous
  refine (((jet_int (F := F) (C := p.κ * 36 * p.V) zero_lt_one (by payfund []) ?_ ?_ t).congr
    ?_).sub (JetBoundAt.const B)).weaken (by payfund [hB])
  · intro y
    exact (hG.comp (continuous_id.sub continuous_const)).smul ((continuous_wave _).smul
      (hf.comp (continuous_const.add (continuous_id.smul continuous_const))))
  · intro r hr y
    have hg : JetBoundAt j 2 p.κ⁻¹ (fun z => G (r - z)) y (p.κ * 36) :=
      ((jet_wide p j _).mul (taper_jet (by payfund []))).pull (a := r)
        (-ContinuousLinearMap.id ℝ ℝ) (by simp)
    refine hg.smul ((JetBoundAt.const _).weaken ?_)
    simpa [norm_smul] using hu r hr
  · exact he

end

/-! ## Conclusion -/

lemma good {p : TierBudgets} [LPBase p] : LPGood p := by
  constructor <;> intro E _ R _ _ <;>
    obtain rfl : R = NormedSpace.complexToReal := space_eq
  · -- Packet test: translate to center the multiplier at angular frequency k − l.
    intro f k l hf
    let g t := taper t • wave (-l) t • f t
    have hg : Envelope p g := .of_taper hf
    have he : p.band1 k f = ∫ r, window p (l - k) r • 𝓕 g r := by
      rw [← ft_swap (int_window ..) hg.toSmallSupport.int, band1_eq]
      congr 1; funext t
      simp only [g, ft_window, TierBudgets.lpKernel, kernel, smul_smul]
      congr 1
      rw [show -k = l - k + -l by ring, wave_add']; ring
    have h0 : g 0 = f 0 := by simp [g, taper_one (t := 0) (by norm_num)]
    rw [he, ← h0]
    constructor <;> intro h
    · simpa using hg.test (continuous_window p (l - k)) (fun _ => norm_taper _)
        (a := 1) (by simp) (fun _ => window_near h)
    · simpa using hg.test (continuous_window p (l - k)) (fun _ => norm_taper _)
        (a := 0) (by simp) (fun _ => window_far h)
  · -- Rebound: rewrite as a derivative on a plot; apply interpolation.
    intro f hf k x B hB d hu hd
    have hl : HasDerivAt (fun t : ℝ => p.px k f (x + t • unitVec 0))
        (partialDeriv 0 (p.px k f) x) 0 :=
      ((p.contDiff_band _ _ (by decide) hf).differentiable
        one_ne_zero x).hasFDerivAt.hasLineDerivAt _
    have he : HasDerivAt (fun t => wave (-k) t • p.px k f (x + t • unitVec 0) - B)
        (partialDeriv 0 (p.px k f) x - (Complex.I * k) • p.px k f x) 0 := by
      simpa [sub_eq_add_neg] using ((hasDerivAt_wave (-k) 0).smul hl).sub_const B
    rw [← he.deriv]
    refine interp_lp p ?_ (jet_packet hf.continuous k hB hu)
    intro y hy
    rw [show B = wave (-k) y • wave k y • B by rw [smul_smul, wave_neg_mul, one_smul],
      ← smul_sub, norm_smul, norm_wave, one_mul]
    exact hd y hy

end VorticityPreparation.LayerGeneration.Purify.LP

namespace VorticityPreparation.LayerGeneration.Purify

public lemma LPTheory.good : ∀ᶠ p in funded, LPGood p :=
  (Tuned.hard_big LP.constant).mono fun _ hp => by
    let := LP.base hp
    exact LP.good

end VorticityPreparation.LayerGeneration.Purify

end

end OAI.MathematicalPhysics.NavierStokes
