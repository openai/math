module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraMixed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Raw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectralEnergy
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraSample
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PairUnique

/-!
# Side conditions for the spectral energy theorem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]


open scoped Frobenius

theorem integrable_sample_entry {F : TimeGroup G → ℂ} (hf : IsSignal F)
    (ρ : UDual G) (t : ℝ) (i j) :
    Integrable (fun z ↦ F z * ρ.ρ z.2⁻¹ i j * Complex.exp (Complex.I * t * z.1.toAdd))
      (kappa G) :=
  ((hf.mul_continuous ((ρ.urep.continuous_ρ.comp continuous_snd.inv).matrix_elem i j)).mul_continuous
    (by fun_prop)).integrable

theorem measurable_sample_hsSq {F : TimeGroup G → ℂ} (hf : IsSignal F) (ρ : UDual G) :
    Measurable (fun t ↦ ENNReal.ofReal (hsSq (sample F ρ t))) := by
  simp_rw [hsSq_eq_norm_sq]
  exact ((continuous_sample hf.integrable ρ).norm.pow _).measurable.ennreal_ofReal

omit [IsTopologicalGroup G] in
theorem integrable_character (μ : Measure G) [IsFiniteMeasure μ] (ρ : UDual G) :
    Integrable ρ.char μ :=
  ρ.urep.continuous_char.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)


open Multiplicative

theorem rawForward_side [SecondCountableTopology G] (S : Set Nat.Primes)
    (h : Nat.Primes → Measure G) [∀ p, IsProbabilityMeasure (h p)]
    {U V : TimeGroup G → ℝ} (hu : IsSignal U) (hv : IsSignal V) :
    let B (q : Nat.Primes × ℕ+) z y :=
      V (z * (ofAdd (primeTime q), y ^ q.2.val))
    let A q z := U z * ∫ y, B q z y ∂h q.1
    Integrable (fun z ↦ U z * Real.exp (-z.1.toAdd / 2)) (kappa G) ∧
    Integrable (fun z ↦ V z * Real.exp (z.1.toAdd / 2)) (kappa G) ∧
    (∀ q z, Integrable (B q z) (h q.1)) ∧
    (∀ q, Integrable (A q) (kappa G)) ∧
    (support (fun q ↦ Sᶜ.indicator (fun _ => primeWeight q) q.1 *
      ∫ z, A q z ∂kappa G)).Finite := by
  intro B A
  obtain ⟨C,hC⟩ := hv.bdd
  refine ⟨(hu.mul_continuous (by fun_prop)).integrable,
    (hv.mul_continuous (by fun_prop)).integrable,fun q z ↦ ?_,fun q ↦ ?_,?_⟩
  · exact Integrable.of_bound (hv.measurable.comp (by fun_prop)).aestronglyMeasurable C
      (.of_forall fun _ ↦ hC _)
  · have b : Measurable (Function.uncurry (B q)) :=
      hv.measurable.comp (by fun_prop)
    refine (hu.integrable.norm.mul_const C).mono'
      (hu.measurable.mul b.stronglyMeasurable.integral_prod_right.measurable).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    unfold A
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa using norm_integral_le_of_norm_le_const (μ := h q.1) (f := B q z)
      (.of_forall fun _ ↦ hC _)
  · have e (q) : ∫ z, A q z ∂kappa G = ∫ y, primeCorr U V q y ∂h q.1 :=
      (integral_mulCorr _ _ hu hv (continuous_primeShift q).measurable).symm
    simp_rw [e]
    exact finite_support_primeTerm S h hu hv

theorem rawCross_polarization [SecondCountableTopology G] (S : Set Nat.Primes)
    (h : Nat.Primes → Measure G) [∀ p, IsFiniteMeasure (h p)]
    {U V : TimeGroup G → ℝ} (hu : IsSignal U) (hv : IsSignal V) :
    let P f := rawForward S h f f
    rawCross S h U V = P (U+V) - P U - P V := by
  dsimp
  rw [rawCross,rawForward_add_left _ _ hu hv (hu.add hv),rawForward_add_right _ _ hu hu hv,
    rawForward_add_right _ _ hv hu hv]
  ring

open scoped Classical ContDiff in
theorem IsSpectralPair.represents_side
    {S : Set Nat.Primes} {a : ℝ} {b : Nat.Primes × ℕ+ → ℂ} {μ : Measure ℝ} {r}
    (h : IsSpectralPair S a b μ r) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (angFT f) μ ∧ Integrable (fun t ↦ angFT f t * r t) ∧
      Integrable (fun x ↦ ((Real.exp (x/2)+Real.exp (-x/2) : ℝ) : ℂ) * f x) ∧
      (support (fun m : Nat.Primes × ℕ+ ↦
        if m.1 ∈ S then 0 else (primeWeight m : ℂ) *
          (b m * f (primeTime m) + conj (b m) * f (-primeTime m)))).Finite := by
  have := h.temperate
  refine ⟨integrable_angFT_of_hasCompactSupport hf hc,
    h.poly.integrable_mul (angFTCLM (hc.toSchwartzMap hf)),integrable_pole hf.continuous hc,
    ((finite_support_comp_primeTime hc).union
      (finite_support_comp_primeTime (hc.comp_homeomorph (Homeomorph.neg ℝ)))).subset ?_⟩
  intro m hm
  by_cases h : f (primeTime m) = 0
  · right; intro hn; apply hm
    change f (-primeTime m) = 0 at hn
    simp [h, hn]
  · exact .inl h

end OAI.NumberTheory.Langlands.ArithmeticIntersections
