module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.RealizationAggregate
public import OAI.NumberTheory.Langlands.PriceArchAPI
public import OAI.Analysis.Langlands.Corr
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraSample
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.MatchesFrob
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.EnergyForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArtinComparison.ArtinAPI
public import OAI.NumberTheory.Langlands.UnitaryDualUnit

import OAI.NumberTheory.Langlands.FourierNorm
import OAI.NumberTheory.Langlands.Approximation
import OAI.NumberTheory.Langlands.TimeCorrWeil
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleConv
import OAI.NumberTheory.Langlands.ArithmeticIntersections.RawKernelCorr
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraTrivial
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectralEnergy
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.AggregateArch
import OAI.GroupTheory.Langlands.FiniteCentral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PricingBounds
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PrimeRows
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.MeasureTheory.Langlands.FiniteHaarProbability

/-!
# Echoes

Test the aggregate explicit formula on the autocorrelation (echo) of a
signal. Local side: precisely the overlaps on the underlying profile,
plus archimedean cost. Spectral side: mode test transform is trace.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open Analysis.Langlands GroupTheory.Langlands MeasureTheory.Langlands Langlands

open _root_.MeasureTheory Real Langlands.TimeGroup Multiplicative _root_.NumberField
open scoped ComplexConjugate BigOperators Matrix Frobenius

variable {K : Type} [Field K] [NumberField K]
  (f : Profile Gal(K/ℚ)) (ρ : UDual Gal(K/ℚ))

local notation "G" => Gal(K/ℚ)

/-- Echo on a profile. -/
def echo (g : G) (x : ℝ) : ℂ :=
  (mulCorr (kappa G) f.signal f.signal (ofAdd x, g) : ℝ)

lemma integral_label (F : G → ℂ) :
    ∫ g, F g ∂haarProb G = 𝔼 g, F g := by
  rw [integral_fintype Integrable.of_finite]
  simp [haarProb_real_singleton, Nat.card_eq_fintype_card, Complex.real_smul,
    Finset.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]

private lemma integral_trace {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {n : Type} [Fintype n] {X : α → Matrix n n ℂ} (h : Integrable X μ) :
    ∫ x, (X x).trace ∂μ = (∫ x, X x ∂μ).trace :=
  (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap.integral_comp_comm h

lemma trace_label (F : G → ℂ) :
    (ρ.fourier F).trace = 𝔼 g, conj (ρ.char g) * F g := by
  rw [UDual.fourier, URep.fourier, ← integral_trace Integrable.of_finite, integral_label]
  refine Finset.expect_congr rfl fun g _ => ?_
  rw [Matrix.trace_smul]
  change F g * ρ.urep.char g⁻¹ = _
  rw [ρ.urep.char_inv, mul_comm]

lemma trace_sample {F : TimeGroup G → ℂ} (hF : Integrable F (kappa G)) (t : ℝ) :
    (sample F ρ t).trace = angFT (modeTest (fun g x => F (ofAdd x, g)) ρ) t := by
  have hi : Integrable (fun x => timeChar t (ofAdd x) • ρ.fourier (fun g => F (ofAdd x, g))) :=
    (integrable_label_fourier hF ρ).bdd_smul 1
      ((timeChar t).continuous.comp continuous_id'.ofAdd).aestronglyMeasurable
      (ae_of_all _ fun x => (norm_timeChar _ _).le)
  rw [sample_eq_angFT hF]
  refine (integral_trace hi).symm.trans ?_
  simp_rw [Matrix.trace_smul, trace_label]
  rfl

lemma echo_neg (g : G) (x : ℝ) : echo f (g⁻¹) (-x) = conj (echo f g x) := by
  rw [echo, echo, ofReal_mulCorr, ofReal_mulCorr]
  exact mulCorr_inv _ _ _ (ofAdd x, g)

lemma echo_eq (g : G) :
    echo f g = fun x => 𝔼 h, timeCorr (track f h) (track f (h * g)) x := by
  funext x
  have hs := f.signal.isSignal.map Complex.continuous_ofReal Complex.ofReal_zero
  rw [echo, ofReal_mulCorr, mulCorr]
  refine (integral_prod_symm _ (integrable_mulCorr (kappa G) hs hs (ofAdd x, g))).trans ?_
  rw [integral_label]
  rfl

variable [IsGalois ℚ K]

lemma echo_overlaps (v : FinPlace K) :
    ∑' j, aggRow v (echo f) j = overlap v f f := by
  refine (tsum_congr fun j => ?_).trans (hasSum_overRow v f f).tsum_eq
  exact (overRow_corr v f f j).symm

lemma matches_frob : MatchesFrob K (ramPrimes K) (frobLaw K) := by
  apply MatchesFrob.of_cofinite
  refine .of_forall fun p _ => ?_
  rw [frobLaw, ae_iff, Measure.smul_apply, Measure.finsetSum_apply]
  refine (congrArg (_ • ·) (Finset.sum_eq_zero fun w _ => ?_)).trans (smul_zero _)
  rw [Measure.dirac_apply, Set.indicator_of_notMem]
  exact Classical.not_not.mpr ⟨w, w.property, rfl⟩

omit [IsGalois ℚ K] in
lemma echo_arch (c : G) (hw : ∀ g h, IsWeilTest (timeCorr (track f g) (track f h))) :
    aggArch c (echo f) - log (rootDiscr K) * (echo f 1 0).re = -(2 * archCost K c f) := by
  have h (g : G) (u : ℂ) :
      archDist u (echo f g) = 𝔼 h, archDist u (timeCorr (track f h) (track f (h * g))) := by
    rw [echo_eq]
    exact archDist_expect (fun h => hw h (h*g)) _ _
  unfold aggArch archCost archDiag archChord
  simp_rw [h]
  rw [echo_eq, ← Finset.expect_add_distrib]
  simp_rw [← Finset.expect_sub_distrib, expect_re, mul_one]
  rw [Finset.expect_comm, Finset.mul_expect]
  simp_rw [Finset.expect_sub_distrib]
  ring

omit [IsGalois ℚ K] in
lemma weil_echo {f : Profile G} (hf : TrackGood f) (g : G) :
    IsWeilTest (echo f g) := by
  rw [echo_eq]
  exact weil_expect (fun h => isWeilTest_timeCorr (hf h) (hf (h * g))) _

omit [IsGalois ℚ K] in
lemma angFT_echo (t : ℝ) : angFT (modeTest (echo f) ρ) t = bill f ρ t := by
  let F : TimeGroup G → ℂ := fun z => f.signal z
  have hs : IsSignal F := f.signal.isSignal.map Complex.continuous_ofReal Complex.ofReal_zero
  have hi : Integrable F (kappa G) := hs.integrable
  have hci : Integrable (fun z => conj (F z⁻¹)) (kappa G) := by
    simpa only [F, Complex.conj_ofReal] using hi.comp_inv
  have he : echo f = fun g x => mulCorr (kappa G) F F (ofAdd x, g) :=
    funext fun g => funext fun x => ofReal_mulCorr _ _ _ _
  rw [he, ← trace_sample ρ (hs.mulCorr hs).integrable, mulCorr_eq_mulConv,
    sample_mulConv hci hi, sample_conj_inv hi,
    Matrix.trace_mul_comm, trace_conjTranspose_mul_self, bill, hsSq_eq_norm_sq]
  rfl

lemma bills_echo {f : Profile G} (hf : TrackGood f)
    (hs : IsSpectrum (ramPrimes K) (frobLaw K)) : IntegrableBills f := by
  intro ρ
  simpa [Function.comp_def, angFT_echo] using
    ((isWeilTest_modeTest (weil_echo hf) ρ).integrable_angFT (hs.pair ρ).growth).re

omit [IsGalois ℚ K] in
lemma pole_echo :
    pole (modeTest (echo f) 1) = ↑(2 * (f.mass * f.moment) : ℝ) := by
  let C := mulCorr (kappa G) f.signal f.signal
  let w := fun x => exp (x / 2) + exp (-x / 2)
  have hf := f.signal.isSignal
  have hc : IsSignal C := hf.mulCorr hf
  have hi : Integrable (fun z => w z.1.toAdd * C z) (kappa G) :=
    (hc.continuous_mul (by unfold w; fun_prop)).integrable
  suffices h : ∫ z, w z.1.toAdd * C z ∂kappa G = 2 * (f.mass * f.moment) by
    rw [← h, ← integral_complex_ofReal, kappa, integral_prod _ hi.ofReal]
    simp_rw [Complex.ofReal_mul, integral_const_mul, integral_label, pole, modeTest,
      UDual.char_one, Pi.one_apply, map_one, one_mul]
    rfl
  have hs : ∫ z, w z.1.toAdd * C z ∂kappa G =
      poleMoment C (1/2) + poleMoment C (-(1/2)) := by
    simp_rw [w, add_mul]
    rw [integral_add]
    · simp only [poleMoment, neg_div, neg_mul, one_div_mul_eq_div, mul_comm (C _)]
    all_goals exact (hc.continuous_mul (by fun_prop)).integrable
  rw [hs, poleMoment_mulCorr hf hf, poleMoment_mulCorr hf hf, neg_neg, ← neg_div,
    pole_mass, pole_moment]
  ring

variable [Fintype (UDual Gal(K/ℚ))] {f : Profile Gal(K/ℚ)}

lemma sum_wave_echo (hb : IntegrableBills f) :
    ∑' ρ, modeWave (ramPrimes K) (frobLaw K) ρ (modeTest (echo f) ρ) =
      ↑(-(2 * intercept K f) : ℝ) := by
  classical
  simp_rw [tsum_fintype, modeWave, angFT_echo, integral_complex_ofReal, Finset.sum_sub_distrib]
  have h : (∑ ρ : UDual G, (poleCoeff ρ : ℂ) * pole (modeTest (echo f) ρ)) =
      pole (modeTest (echo f) 1) := by
    simp [poleCoeff_ite, apply_ite, ite_mul]
  rw [h, pole_echo, intercept, hb.real_energy, mul_sub, neg_sub, Finset.mul_sum,
    Complex.ofReal_sub, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  push_cast
  ring

theorem arch_echo [ArtinComparison]
    (hs : IsSpectrum (ramPrimes K) (frobLaw K)) (A : Aggregate K)
    {φ : K →+* ℂ} {c : G} (hc : ComplexEmbedding.IsConj φ c)
    (hf : TrackGood f) :
    intercept K f + (∑' v : FinPlace K, (Place.finite v).weight * overlap v f f) / 2 =
      archCost K c f := by
  have hw := weil_echo hf
  have h := A.formula hc hw (echo_neg f)
  simp_rw [← fun ρ => ArtinComparison.wave hs matches_frob ρ (isWeilTest_modeTest hw ρ),
    sum_wave_echo (bills_echo hf hs), echo_overlaps,
    echo_arch f c (fun g h => isWeilTest_timeCorr (hf g) (hf h)), Complex.ofReal_inj] at h
  linarith

omit [Fintype (UDual G)] in
theorem arch_price [ArtinComparison]
    (hs : IsSpectrum (ramPrimes K) (frobLaw K)) (A : Aggregate K) : ArchPrice K := by
  have : Finite (UDual G) := finiteUDual_of_finite
  let := Fintype.ofFinite (UDual G)
  refine ⟨fun hf => (bills_echo hf hs).finite, fun hc => arch_echo hs A hc,
    fun k hk => quadratic_intercept k (fun i => bills_echo (hk i) hs), ?_⟩
  let φ : K →+* ℂ := Classical.choice inferInstance
  obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ
    (ComplexEmbedding.conjugate φ) (Subsingleton.elim ..)
  have hc : ComplexEmbedding.IsConj φ σ.symm := hσ.symm
  exact intercept_leg_of_arch hc (fun _ => arch_echo hs A hc)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
