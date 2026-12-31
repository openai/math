module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
public import OAI.NumberTheory.Langlands.UnitaryDualUnit
import OAI.NumberTheory.Langlands.PoleCoeff
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraSample
import OAI.NumberTheory.Langlands.UDual.FourierPoly

/-!
# The trivial mode
-/

public section

open MeasureTheory
open scoped Real
open OAI.NumberTheory.Langlands.TimeGroup

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G]

lemma poleCoeff_ite (ρ : UDual G) [Decidable (ρ = 1)] :
    poleCoeff ρ = if ρ = 1 then 1 else 0 := by
  rw [poleCoeff_ite_of_iso ρ 1 UDual.rep_one.symm]
  split_ifs <;> rfl

lemma poleCoeff_one : poleCoeff (1 : UDual G) = 1 := by
  classical
  rw [poleCoeff_ite, ite_eq_left rfl]

variable [MeasurableSpace G] {h : Nat.Primes → Measure G}

lemma charMoment_one_mass (μ : Measure G) :
    charMoment μ 1 = μ.real Set.univ := by simp [charMoment]

lemma charMoment_one (μ : Measure G) [IsProbabilityMeasure μ] : charMoment μ 1 = 1 := by
  simp [charMoment_one_mass]

variable [IsTopologicalGroup G] [BorelSpace G]

lemma traceCoeff_one (hp : ∀ p, IsProbabilityMeasure (h p)) :
    traceCoeff h 1 = 1 := by
  funext m
  simp [traceCoeff_eq_charMoment, charMoment_one_mass,
    map_measureReal_apply (by fun_prop : Measurable (fun g : G => g ^ m.2.val))
      MeasurableSet.univ]

variable (S : Set Nat.Primes)

lemma modeMeasure_one (hp : ∀ p, IsProbabilityMeasure (h p)) :
    modeMeasure S h 1 = spectralMeasure S 1 1 := by
  rw [modeMeasure, poleCoeff_one, traceCoeff_one hp]

/-- For the further equality to `scalarResidual`, see `ScalarSpectrum.eq_spectralResidual`. -/
lemma modeResidual_one (hp : ∀ p, IsProbabilityMeasure (h p)) :
    modeResidual S h 1 = spectralResidual S 1 1 := by
  rw [modeResidual, poleCoeff_one, traceCoeff_one hp]

variable {S}

lemma IsSpectrum.modeMeasure_one (hs : IsSpectrum S h) :
    modeMeasure S h 1 = spectralMeasure S 1 1 :=
  _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.modeMeasure_one S hs.prob

lemma IsSpectrum.scalar_one (hs : IsSpectrum S h) :
    ScalarSpectrum S (modeMeasure S h 1) := hs.modeMeasure_one.symm ▸ hs.scalar

lemma IsSpectrum.gap (hs : IsSpectrum S h) : 0 ∉ (modeMeasure S h 1).support :=
  hs.scalar_one.gap

variable [CompactSpace G]

lemma sample_one (F : TimeGroup G → ℂ) (t : ℝ) :
    sample F 1 t =
      (∫ z, F z * Complex.exp (Complex.I * t * z.1.toAdd) ∂kappa G) • 1 := by
  ext i j
  by_cases h : i = j <;> simp [sample, Matrix.one_apply, h]

lemma sample_scalar {f : ℝ → ℂ} (hf : Integrable f) (ρ : UDual G)
    [Decidable (ρ = 1)] (t : ℝ) :
    sample (fun z => f z.1.toAdd) ρ t =
      if ρ = 1 then angFT f t • 1 else 0 := by
  have hs := sample_sep hf (g := fun _ => 1) (integrable_const _) ρ t
  simp only [mul_one] at hs
  have e : (fun _ : G => (1 : ℂ)) = ⇑((1 : UDual G).poly 1) := by
    funext g
    simp [UDual.poly_one_apply]
  rw [hs, e]
  split
  · subst ρ; rw [UDual.fourier_poly]
  · rw [UDual.fourier_poly_ne ρ ‹_›, smul_zero]

private lemma hs_one_aux {n : ℕ} (hn : n = 1) (c : ℂ) :
    hsSq (c • (1 : Matrix (Fin n) (Fin n) ℂ)) = ‖c‖ ^ 2 := by
  subst n
  simp [hsSq]

lemma hsSq_sample_one (F : TimeGroup G → ℂ) (t : ℝ) :
    hsSq (sample F 1 t) = ‖∫ z, F z * Complex.exp (Complex.I * t * z.1.toAdd) ∂kappa G‖ ^ 2 :=
  (congrArg hsSq (sample_one F t)).trans (hs_one_aux UDual.dim_one _)

lemma spectralEnergy_scalar (M : UDual G → Measure ℝ) {f : ℝ → ℂ} (hf : Integrable f) :
    spectralEnergy M (fun z => f z.1.toAdd) =
      ENNReal.ofReal (1 / (4 * π)) *
        ∫⁻ t, ENNReal.ofReal (‖angFT f t‖ ^ 2) ∂M 1 := by
  classical
  rw [spectralEnergy, tsum_eq_single (1 : UDual G)]
  · simp only [sample_scalar hf, ↓reduceIte, hs_one_aux UDual.dim_one]
    simp
  · intro ρ h
    simp [sample_scalar hf, h, hsSq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections
