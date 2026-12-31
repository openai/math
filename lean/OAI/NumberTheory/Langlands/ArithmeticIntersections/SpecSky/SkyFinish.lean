module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.SkyKernel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.Sky
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectralEnergy
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SkyBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraSample
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResidualInversion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Rectangle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RawKernelMode
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PulseFT
import OAI.NumberTheory.Langlands.ArithmeticIntersections.OriginCompletion
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelGrowth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CharMoment
import OAI.NumberTheory.Langlands.ArithmeticIntersections.CentralMeasure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.BetaOsc
import OAI.NumberTheory.Langlands.UnitDecay
import OAI.NumberTheory.Langlands.Explicit.PrimeBump
import OAI.NumberTheory.Langlands.InvertsTest
import OAI.NumberTheory.Langlands.Beta
import OAI.NumberTheory.Langlands.UDual.Schur
import OAI.NumberTheory.Langlands.PeterWeylDual
import OAI.NumberTheory.Langlands.UDual.FourierPoly
import OAI.NumberTheory.Langlands.FourierMeasure
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Completing the spectral pair
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate

namespace SpecSky

open Analysis.Langlands MeasureTheory.Langlands

open Multiplicative
open scoped Frobenius Matrix Real Topology ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G}
variable {s : SpecSky E S h}

/-! ## Centrality from the positive-time kernel -/

section

variable [T2Space G] [SecondCountableTopology G]

open ProbabilityTheory

variable {K : Kernel ℝ G}
variable {X : UDual G} {A : X.Mat}

omit [SecondCountableTopology G] in
private lemma Represents.bump (k : s.Represents K) (hz : X.poly A 1 = 0)
    (m : Nat.Primes × ℕ+) (hm : m.1 ∉ S)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {δ : ℝ} (hp : 0 < δ) (gp : ∀ x ≤ δ, f x = 0)
    (gap : ∀ q ≠ m, f (primeTime q) = 0) :
    (∫ x, f x * ∫ y, X.poly A y ∂K x ∂betaMeasure S) =
      -(primeWeight m * ((∫ y, X.poly A (y ^ m.2.val) ∂h m.1) * f (primeTime m))) := by
  classical
  let b (q : Nat.Primes × ℕ+) := ∫ y, X.poly A (y ^ q.2.val) ∂h q.1
  have n (q) := gp (-primeTime q) (by linarith [primeTime_pos q])
  have fine := Fine.poly hf hc X A
  have e := k.eq fine hp fun z h ↦ by simp [sep,gp _ h]
  rw [D,L_hat_poly s hf hc,hz,zero_div,zero_mul,mul_zero,sub_zero,
    rawKernel_eq _ _ fine.signal 0 b f] at e
  · simp only [sep,toAdd_ofAdd,integral_const_mul] at e
    rw [← e,timeKernel,tsum_eq_single m]
    · simp [hm,n,b]
    · intro q hq; simp [gap q hq,n]
  · intro x
    simp [sep,integral_const_mul,isCentralMeasure_haarProb.integral_poly,hz]
  · intro q _; simp [sep, primeShift, integral_const_mul,b,mul_comm]
  · intro q _; simp [sep, primeShift,n]

omit [SecondCountableTopology G] in
private lemma Represents.poly (k : s.Represents K) (hz : X.poly A 1 = 0)
    (p : Nat.Primes) (hp : p ∉ S) :
    ∫ y, X.poly A y ∂h p = 0 := by
  have := k.prob
  let m : Nat.Primes × ℕ+ := (p,1)
  let T := primeTime m
  have ht : 0 < T := primeTime_pos m
  have ha : ∀ᵐ x ∂betaMeasure S, x ≠ T := by
    simpa [ae_iff,T,betaMeasure_singleton] using
      (primeMeasure_primeTime_of_notMem (m := m) hp)
  choose φ hd hc hgap hT hb hprime using fun n : ℕ ↦ Explicit.exists_prime_bump m
    (inter_mem (lt_mem_nhds (half_lt_self ht))
      (Metric.ball_mem_nhds T (show (0:ℝ) < 1/(n+1) by positivity)))
  let f (n) (x : ℝ) := (x : ℂ) * φ n x
  let B x := ∫ y, X.poly A y ∂K x
  have fd (n) : ContDiff ℝ ∞ (f n) := Complex.ofRealCLM.contDiff.mul (hd n)
  have lim : Tendsto (fun n ↦ ∫ x, f n x * B x ∂betaMeasure S) atTop (𝓝 0) := by
    rw [show (0 : ℂ) = ∫ _x, (0:ℂ) ∂betaMeasure S by simp]
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_)
      (s.input.sparse.integrable_beta_id.abs.mul_const ‖X.poly A‖) (fun n ↦ ?_) ?_
    · exact (fd n).continuous.aestronglyMeasurable.mul
        (X.poly A).continuous.stronglyMeasurable.integral_kernel.aestronglyMeasurable
    · refine .of_forall fun x ↦ ?_
      unfold f
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      refine mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (hb n x)) ?_
        (norm_nonneg _) (abs_nonneg _)
      simpa using norm_integral_le_of_norm_le_const (μ := K x)
        (.of_forall (X.poly A).norm_coe_le_norm)
    · filter_upwards [ha] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (gt_mem_nhds (dist_pos.mpr hx))] with n hn
      have : φ n x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hn.not_ge (hgap n h).2.le
      simp [f,this]
  let a := ∫ y, X.poly A y ∂h p
  have eq : -(primeWeight m * (a * T)) = 0 := by
    refine tendsto_nhds_unique tendsto_const_nhds (lim.congr fun n ↦ ?_)
    have r := k.bump hz m hp (fd n) (hc n).mul_left (half_pos ht)
      (fun x hx ↦ mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
        (fun h ↦ (hgap n h).1.not_ge hx))) (fun q h ↦ mul_eq_zero_of_right _ (hprime n q h))
    unfold B
    rw [r,show f n (primeTime m) = T from by simp [f,hT,T]]
    simp [a,m]
  simpa [(primeWeight_pos m).ne',ht.ne'] using eq

lemma Represents.central (k : s.Represents K) (p : Nat.Primes) (hp : p ∉ S) :
    IsCentralMeasure (h p) := by
  rw [isCentralMeasure_iff]
  have := s.input.prob
  intro g
  let c (x : G) := g * x * g⁻¹
  have hc : Continuous c := by fun_prop
  refine measure_ext_of_integral_ρ fun Y ↦ ?_
  have eq (A : Y.Mat) : ∫ x, Y.poly A x ∂(h p).map c = ∫ x, Y.poly A x ∂h p := by
    let B := Y.ρ g⁻¹ * (A * Y.ρ g) - A
    have e (x) : Y.poly B x = Y.poly A (c x) - Y.poly A x := by
      unfold B c
      rw [UDual.poly_apply, UDual.poly_apply, UDual.poly_apply, sub_mul, Matrix.trace_sub,
        mul_sub,map_mul,map_mul,← mul_assoc A _ (Y.ρ g⁻¹), ← mul_assoc A,
        Matrix.trace_mul_cycle _ _ (Y.ρ g⁻¹)]
    rw [integral_map hc.measurable.aemeasurable (Y.poly A).continuous.aestronglyMeasurable,
      ← sub_eq_zero, ← integral_sub]
    · simp_rw [← e]
      exact k.poly (by rw [e]; simp [c]) p hp
    · exact ((Y.poly A).continuous.comp hc).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact (Y.poly A).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  ext i j
  have a := eq (Matrix.single j i 1)
  rw [UDual.integral_poly, UDual.integral_poly, Matrix.trace_single_mul,
    Matrix.trace_single_mul,one_smul,one_smul] at a
  exact mul_left_cancel₀ (by exact_mod_cast Y.dim_pos.ne') a

lemma Represents.positive_time (k : s.Represents K) (X : UDual G)
    {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {δ : ℝ} (hp : 0 < δ) (gap : ∀ x ≤ δ, f x = 0) :
    timeKernel S (poleCoeff X) (traceCoeff h X) f -
      (∫ t, angFT f t ∂s.M X) / (2*π) =
        ∫ x, f x * charMoment (K x) X ∂betaMeasure S := by
  have := s.input.prob
  have nz : (X.dim:ℂ) ≠ 0 := by exact_mod_cast X.dim_pos.ne'
  let A : X.Mat := ((X.dim:ℂ)^2)⁻¹ • (1:X.Mat)
  have p (g) : X.poly A g = X.char g / X.dim := by
    rw [UDual.poly_apply]
    unfold A
    rw [smul_mul_assoc, one_mul, Matrix.trace_smul,smul_eq_mul]
    change X.dim * (_ * X.char g) = _
    field_simp
  have one : X.poly A 1 = 1 := by rw [p]; simp [UDual.char,URep.char,UDual.dim,X.dim_pos.ne']
  have fine := Fine.poly hf hc X A
  have e := k.eq fine hp fun z hz ↦ by simp [sep,gap _ hz]
  rw [D,L_hat_poly s hf hc,one, rawKernel_eq_of_mode _ _ k.central fine.signal X
    (fun x ↦ ⟨f x.toAdd • A,fun g ↦ by symm; rw [UDual.poly_smul]; rfl⟩)] at e
  simp only [sep,toAdd_ofAdd,one,mul_one,integral_const_mul] at e
  simp only [p,integral_div] at e
  unfold charMoment
  rw [← e]
  ring

end

/-! ## Summability of the sky measures -/

section

private lemma label (X : UDual G) :
    ∃ f ∈ trig G, (∀ y, 0 < (f y).re) ∧ X.fourier (fun y ↦ ((f y).re : ℂ)) ≠ 0 := by
  let r (f : C(G,ℂ)) (y) := ((f y).re : ℂ)
  have ri (f) : Integrable (r f) (haarProb G) :=
    integrable_haarProb_continuous (by unfold r; fun_prop)
  by_contra! h
  have z {f : C(G,ℂ)} (hf : f ∈ trig G) : X.fourier (r f) = 0 := by
    let g : C(G,ℂ) := ((‖f‖+1:ℝ):ℂ) • 1
    have hg : g ∈ trig G := (trig G).smul_mem _ one_mem_trig
    have gp (y) : 0 < (g y).re := by simp [g]; positivity
    have fp (y) : 0 < ((f+g) y).re := by
      have a := (Complex.abs_re_le_norm (f y)).trans (f.norm_coe_le_norm y)
      simp [g]
      linarith [neg_le_abs (f y).re]
    rw [show r f = r (f+g) - r g by ext; simp [r], X.fourier_sub (ri _) (ri _)]
    exact sub_eq_zero.mpr ((h _ ((trig G).add_mem hf hg) fp).trans (h _ hg gp).symm)
  let f := X.poly 1
  let g := (-Complex.I) • f
  have hf : f ∈ trig G := X.poly_mem_trig 1
  have hg : g ∈ trig G := (trig G).smul_mem _ hf
  have e : X.fourier f = 0 := by
    rw [show (f : G → ℂ) = r f + Complex.I • r g by funext y; apply Complex.ext <;> simp [g,r],
      X.fourier_add (ri _) ((ri _).smul _), X.fourier_smul,z hf,z hg]
    simp
  have : Nonempty (Fin X.dim) := ⟨⟨0,X.dim_pos⟩⟩
  exact one_ne_zero ((X.fourier_poly 1).symm.trans e)

private lemma finite_sample {F : TimeGroup G → ℂ} {M}
    (hf : Integrable F (kappa G)) (h : spectralEnergy M F < ⊤) (X : UDual G) :
    Integrable (fun t ↦ ‖sample F X t‖ ^ 2) (M X) := by
  rw [spectralEnergy_eq] at h
  refine ⟨((continuous_sample hf X).norm.pow _).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mpr ?_⟩
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  by_contra! hn
  apply h.not_ge
  refine le_trans ?_ (mul_le_mul_right (ENNReal.le_tsum X) _)
  rw [top_unique hn, ENNReal.mul_top (by exact_mod_cast X.dim_pos.ne'),
    ENNReal.mul_top (by positivity)]

lemma Exact.summable [T2Space G] (he : s.Exact) (X) :
    Integrable (fun t ↦ (1+t^2)⁻¹) (s.M X) := by
  obtain ⟨f,hf,hp,hne⟩ := label X
  have fin := s.input.toIsEnergy.rectangle_lt_top s.input.cap 1 one_pos hf hp
  have hs := isSignal_rectangle 1 1 f
  rw [he _ hs (rectangle_nonneg _ _ fun y ↦ (hp y).le)] at fin
  let g (y) := ((f y).re : ℂ)
  let A := X.fourier g
  obtain ⟨c,hc,hb⟩ := pulsePower_lower one_pos one_pos
  have i := finite_sample hs.integrable.ofReal fin X
  apply (i.div_const (c * ‖A‖^2)).mono' (by fun_prop)
  refine .of_forall fun t ↦ ?_
  have eq : (fun z ↦ (rectangle 1 1 f z : ℂ)) =
      fun z ↦ (pulse 1 1 z.1.toAdd : ℂ) * g z.2 := by ext; simp [rectangle,g]
  have ag : 0 < ‖A‖ := norm_pos_iff.mpr hne
  rw [Real.norm_of_nonneg (by positivity)]
  erw [eq, sample_sep (pulse_integrable _ _).ofReal
      (integrable_haarProb_continuous (show Continuous g from by unfold g; fun_prop)),
    norm_smul, mul_pow]
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  change 1 * _ ≤ pulsePower 1 1 t * ‖A‖^2 * _
  rw [one_mul,mul_comm _ (1+t^2), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb t) (sq_nonneg _)

end

/-! ## Completing the spectral pair -/

section

variable [T2Space G] [SecondCountableTopology G]

open ProbabilityTheory

private lemma int_density {u : ℝ → ℝ} (hm : Measurable u)
    (h : ∃ C : ℝ, ∀ t, |u t| ≤ C * Real.log (2 + |t|)) :
    Integrable (fun t ↦ (1+t^2)⁻¹ * |u t|) := by
  obtain ⟨C,hC⟩ := h
  have g : Integrable (fun t ↦ (1+t^2)⁻¹) (weightMeasure volume (fun t ↦ |u t|)) := by
    apply integrable_of_power_decay (C := 2) (by fun_prop)
      ((hasUnitBound_weight_log _ hC).integrable_neg_rpow_log (p := (2:ℕ)) (by norm_num))
    intro t
    rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_abs t,sq_nonneg (1-|t|)]
  simpa only [Real.norm_eq_abs,smul_eq_mul,mul_comm] using
    (integrable_weightMeasure hm.norm (fun t ↦ abs_nonneg (u t))).mp g

private lemma pair_mode (he : s.Exact) (hw : s.Heavy)
    {K : Kernel ℝ G} (k : s.Represents K) (X : UDual G) :
    IsSpectralPair S (poleCoeff X) (traceCoeff h X) (s.M X) (modeResidual S h X) ∧
      HasBetaVariation S (fun x ↦ charMoment (K x) X) (modeResidual S h X) := by
  have := k.prob
  let b x := charMoment (K x) X
  let u t := -2 * (betaOsc S b t).re
  have uz : u 0 = 0 := by simp [u]
  have v : HasBetaVariation S b u :=
    ⟨s.input.sparse,measurable_charMoment K X,fun _ ↦ norm_charMoment_le ..,
      fun _ ↦ by rw [uz]; unfold u; ring⟩
  have hm := v.smooth.continuous.measurable
  have fill : FillsPositive S (poleCoeff X) (traceCoeff h X) (s.M X) u := by
    refine ⟨hm,he.summable X,int_density hm v.log_bound,?_,?_⟩
    · exact fun hf hc ↦ ⟨integrable_angFT_of_hasCompactSupport hf hc,
        (inversion_of_variation v.sparse v.measurable v.bound v.eq (inverts_test hf hc)).1⟩
    · intro f hf hc δ hp gap
      have e : (∫ x, f (-x) * conj (b x) ∂betaMeasure S) = 0 :=
        integral_eq_zero_of_ae ((betaMeasure_ae_pos S).mono fun x hx ↦
          mul_eq_zero_of_left (gap _ (by linarith)) _)
      rw [(inversion_of_variation v.sparse v.measurable v.bound v.eq (inverts_test hf hc)).2,
        gap 0 hp.le]
      simp only [mul_zero, sub_zero,e]
      unfold b
      rw [← k.positive_time X hf hc hp gap]
      rw [zero_sub,mul_neg,mul_sub,mul_div_cancel₀ _ (by simp [Real.pi_ne_zero])]
      ring
  obtain ⟨c,hc⟩ := fill.completion
  have v' : HasBetaVariation S b (fun t ↦ c + u t) :=
    ⟨v.sparse,v.measurable,v.bound,fun t ↦ by rw [v.eq t]; ring⟩
  have p : IsSpectralPair _ _ _ _ _ :=
    ⟨hc,hc.growth v'.log_bound, hw.discrete X,v'.smooth,v'.log_bound⟩
  rw [modeResidual, ← p.eq_spectralResidual]
  exact ⟨p,v'⟩

public lemma Exact.finish (he : s.Exact) (hw : s.Heavy) :
    (∀ p, p ∉ S → IsCentralMeasure (h p)) ∧
    (∀ X, IsSpectralPair S (poleCoeff X) (traceCoeff h X) (s.M X) (modeResidual S h X)) ∧
    ∃ k', HasResidualLaw S h k' := by
  obtain ⟨K,k⟩ := he.kernel
  have := k.prob
  let c (p : G × G) := p.1 * p.2 * p.1⁻¹
  let k' := ((Kernel.const ℝ (haarProb G)).prod K).map c
  have e (x) : k' x = centralize (K x) := by
    unfold k'
    rw [Kernel.map_apply _ (by unfold c; fun_prop), Kernel.prod_apply, centralize_eq_map]
    rfl
  refine ⟨k.central,fun X ↦ (pair_mode he hw k X).1,k',
    ⟨fun x ↦ by rw [e]; infer_instance⟩,
    fun x ↦ by rw [e]; exact isCentralMeasure_centralize _, fun X t ↦ ?_⟩
  simp_rw [e,charMoment_centralize]
  exact (pair_mode he hw k X).2.eq t

end

end SpecSky
end OAI.NumberTheory.Langlands.ArithmeticIntersections
