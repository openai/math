module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # A bandlimited convolution from Laplace continuation -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Era.Edge

open MeasureTheory Set Filter
open scoped Topology

open scoped FourierTransform Real SchwartzMap ContDiff

structure Boundary (u : ℝ → ℂ) : Prop where
  support : ∀ x < 0, u x = 0
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖u x‖ ≤ C
  damped : ∀ z : ℂ, 0 < z.re → Integrable fun x : ℝ => Complex.exp (-z*x) * u x
  laplace : ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z | 0 ≤ z.re} ∧
    ∀ z : ℂ, 0 < z.re → ∫ x : ℝ, Complex.exp (-z*x) * u x = F z

variable {u : ℝ → ℂ}

def average (u : ℝ → ℂ) (φ : 𝓢(ℝ, ℂ)) (h x : ℝ) : ℂ :=
  ∫ t : ℝ, φ t * u (x + h*t)

lemma Boundary.ae (hu : Boundary u) (h x : ℝ) :
    AEStronglyMeasurable (fun t : ℝ => u (x + h*t)) := by
  rcases eq_or_ne h 0 with rfl|hn
  · simp only [zero_mul, add_zero]
    exact aestronglyMeasurable_const
  have hg := ((hu.damped 1 (by simp)).comp_add_left x).comp_mul_left' hn
  have m : Measurable fun t : ℝ => (Complex.exp (-(1:ℂ)*(↑(x+h*t))))⁻¹ := by fun_prop
  refine (m.aestronglyMeasurable.mul hg.aestronglyMeasurable).congr ?_
  exact .of_forall fun _ => inv_mul_cancel_left₀ (Complex.exp_ne_zero _) _

private theorem flip {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    ∫ t, 𝓕 f t * g t = ∫ a, f a * 𝓕 g a := by
  have e : (innerₗ ℝ).flip = innerₗ ℝ := by simp
  have r := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hf hg
  rw [e] at r
  exact r

private def zed (h σ a : ℝ) : ℂ := σ + (↑(2 * π * a / h) : ℂ) * Complex.I

private lemma zed_re (h σ a : ℝ) : (zed h σ a).re = σ := by
  rw [zed, Complex.add_re, Complex.mul_I_re, Complex.ofReal_im, Complex.ofReal_re]
  ring

private def damp (u : ℝ → ℂ) (σ y : ℝ) : ℂ :=
  Complex.exp (-(σ:ℂ)*y) * u y

private def packet (η : 𝓢(ℝ, ℂ)) (F : ℂ → ℂ) (h σ a : ℝ) : ℂ :=
  η a * ((h:ℂ)⁻¹ * F (zed h σ a))

private theorem damped_formula (hu : Boundary u) (η : 𝓢(ℝ, ℂ)) {F : ℂ → ℂ}
    (hf : ∀ z : ℂ, 0 < z.re → ∫ y : ℝ, Complex.exp (-z*y) * u y = F z)
    {h σ : ℝ} (hp : 0 < h) (hs : 0 < σ) (x : ℝ) :
    average (damp u σ) (𝓕 η) h x = 𝓕 (packet η F h σ) (-x / h) := by
  let g t := damp u σ (x + h*t)
  have hg : Integrable g :=
    ((hu.damped (σ:ℂ) hs).comp_add_left x).comp_mul_left' hp.ne'
  unfold average
  rw [SchwartzMap.fourier_coe, flip η.integrable hg]
  conv_rhs => rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext a
  let z := zed h σ a
  have hz : 0 < z.re := by rwa [zed_re]
  let c := Complex.exp (↑(-2 * π * a * (-x/h)) * Complex.I)
  let D (y : ℝ) := Complex.exp (-z*y) * u y
  have hval : 𝓕 g a = c * ((h:ℂ)⁻¹ * F z) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    calc
      _ = c * ∫ t, D (x + h*t) := by
        rw [← integral_const_mul]
        congr 1
        funext t
        unfold g damp c D
        rw [smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
        rw [← mul_assoc (Complex.exp _), ← Complex.exp_add]
        unfold z zed
        congr 2
        push_cast
        have hn : (h:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
        field_simp
        ring
      _ = _ := by
        rw [Measure.integral_comp_mul_left (fun t => D (x+t)) h,
          integral_add_left_eq_self D x, abs_of_pos (inv_pos.mpr hp),
          Complex.real_smul, Complex.ofReal_inv]
        rw [← hf z hz]
  change η a * 𝓕 g a = c * (η a * ((h:ℂ)⁻¹ * F z))
  rw [hval]
  ring

private theorem average_limit (hu : Boundary u) (φ : 𝓢(ℝ, ℂ)) (h x : ℝ) :
    Tendsto (fun σ => average (damp u σ) φ h x) (𝓝[>] 0) (𝓝 (average u φ h x)) := by
  obtain ⟨C,hC,hb⟩ := hu.bounded
  unfold average damp
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖φ t‖ * C) ?_ ?_
    (φ.integrable.norm.mul_const _) ?_
  · refine .of_forall fun σ => ?_
    exact φ.integrable.aestronglyMeasurable.mul
      ((show Measurable (fun t : ℝ => Complex.exp (-(σ:ℂ)*(↑(x+h*t)))) by
        fun_prop).aestronglyMeasurable.mul (hu.ae h x))
  · filter_upwards [self_mem_nhdsWithin] with σ (hs : 0 < σ)
    refine .of_forall fun t => ?_
    rw [norm_mul, norm_mul, Complex.norm_exp]
    gcongr
    let y := x + h*t
    change Real.exp ((-(σ:ℂ))*y).re * ‖u y‖ ≤ C
    rcases lt_or_ge y 0 with hy|hy
    · simp [hu.support y hy, hC]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)).trans (hb _)
    rw [neg_mul, Complex.neg_re, ← Complex.ofReal_mul, Complex.ofReal_re,
      neg_nonpos]
    positivity
  · refine .of_forall fun t => ?_
    have e : ContinuousAt (fun σ : ℝ =>
      φ t * (Complex.exp ((-(σ:ℂ))*(↑(x+h*t))) * u (x+h*t))) 0 := by fun_prop
    simpa using e.continuousWithinAt.tendsto (s := Ioi 0)

private theorem packet_limit (η : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport η) {F : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ F {z | 0 ≤ z.re}) (h b : ℝ) :
    Tendsto (fun σ => 𝓕 (packet η F h σ) b) (𝓝[>] 0)
      (𝓝 (𝓕 (packet η F h 0) b)) := by
  suffices H : ContinuousOn (fun σ => 𝓕 (packet η F h σ) b) (Ici 0) from
    (H 0 self_mem_Ici).mono Ioi_subset_Ici_self
  simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, packet]
  apply continuousOn_integral_of_compact_support hc
  · apply ContinuousOn.mul (by fun_prop)
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.mul continuousOn_const ?_)
    apply hf.continuousOn.comp'
    · unfold zed
      fun_prop
    · intro p hp
      simpa [zed_re] using hp.1
  · intro σ a hs ha
    rw [image_eq_zero_of_notMem_tsupport ha, zero_mul, mul_zero]

private theorem rapid_rep (hu : Boundary u) (η : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport η)
    {h : ℝ} (hp : 0 < h) :
    ∃ g : 𝓢(ℝ, ℂ), ∀ x, average u (𝓕 η) h x = g (-x / h) := by
  obtain ⟨F,hf,hval⟩ := hu.laplace
  let p := packet η F h 0
  have c : HasCompactSupport p := hc.mul_right
  have d : ContDiff ℝ ∞ p := by
    unfold p packet
    refine η.smooth'.mul (contDiff_const.mul ?_)
    rw [contDiff_iff_contDiffAt]
    intro a
    have e := hf (zed h 0 a) (by simp [zed_re])
    apply (e.contDiffAt.restrict_scalars ℝ).comp a
    unfold zed
    change ContDiffAt ℝ ∞ (fun x : ℝ => ↑(0:ℝ) + Complex.ofRealCLM (2*π*x/h) * Complex.I) a
    apply ContDiff.contDiffAt
    fun_prop
  refine ⟨𝓕 (c.toSchwartzMap d), fun x => ?_⟩
  apply tendsto_nhds_unique (average_limit hu _ _ _)
  apply (packet_limit η hc hf h (-x / h)).congr'
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (damped_formula hu η hval hp hσ x).symm

theorem Boundary.smooth (hu : Boundary u) :
    ∃ φ : 𝓢(ℝ, ℂ), (∫ t, φ t = 1) ∧
      ∀ h : ℝ, 0 < h →
        Tendsto (fun x => x * ‖average u φ h x‖) atTop (𝓝 0) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let f := Complex.ofRealCLM ∘ b
  have hc : HasCompactSupport f := b.hasCompactSupport.comp_left (map_zero _)
  let η := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨𝓕 η, ?_, fun h hp => ?_⟩
  · calc
      _ = (𝓕⁻ (𝓕 η)) 0 := by rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]; simp
      _ = _ := by
        rw [FourierTransform.fourierInv_fourier_eq]
        change (b 0 : ℂ) = _
        rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le),
          Complex.ofReal_one]
  obtain ⟨g,hg⟩ := rapid_rep hu η hc hp
  obtain ⟨C,_,hd⟩ := g.decay 2 0
  have hl : Tendsto (fun x => (h^2*C) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  apply squeeze_zero' ?_ ?_ hl
  · filter_upwards [eventually_ge_atTop 0]
    intros; positivity
  filter_upwards [eventually_gt_atTop 0] with x hx
  let y := -x / h
  have hy : y^2 * ‖g y‖ ≤ C := by simpa using hd y
  rw [hg, le_div_iff₀ hx]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hy (sq_nonneg h))
  apply le_of_eq
  unfold y
  field_simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Era.Edge
