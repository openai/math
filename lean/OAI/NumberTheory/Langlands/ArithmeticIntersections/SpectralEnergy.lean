module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraSample
import OAI.NumberTheory.Langlands.Matrix.Frobenius

/-!
# Basic spectral energy properties
-/

public section

open MeasureTheory Multiplicative
open scoped ENNReal Real Matrix ComplexConjugate OAI.Analysis.Langlands.Frobenius

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {F H : TimeGroup G → ℂ}

lemma hsSq_eq_norm_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    hsSq A = ‖A‖ ^ 2 :=
  (Matrix.frobenius_norm_sq A).symm

variable (M : UDual G → Measure ℝ)

lemma spectralEnergy_eq (F : TimeGroup G → ℂ) :
    spectralEnergy M F = ENNReal.ofReal (1 / (4 * π)) *
      ∑' ρ : UDual G, (ρ.dim : ℝ≥0∞) * ∫⁻ t, ‖sample F ρ t‖ₑ ^ 2 ∂M ρ := by
  simp only [spectralEnergy, hsSq_eq_norm_sq, ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm]

lemma spectralEnergy_congr (h : F =ᵐ[kappa G] H) : spectralEnergy M F = spectralEnergy M H := by
  simp only [spectralEnergy, sample_congr h]

@[simp]
lemma spectralEnergy_zero : spectralEnergy M 0 = 0 := by
  simp [spectralEnergy_eq]

lemma spectralEnergy_mono (h : ∀ ρ t, ‖sample F ρ t‖ ≤ ‖sample H ρ t‖) :
    spectralEnergy M F ≤ spectralEnergy M H := by
  rw [spectralEnergy_eq, spectralEnergy_eq]
  refine mul_le_mul_right (ENNReal.tsum_le_tsum (fun ρ => mul_le_mul_right ?_ _)) _
  exact lintegral_mono fun t => pow_le_pow_left' (enorm_le_iff_norm_le.mpr (h ρ t)) _

lemma spectralEnergy_smul (c : ℂ) (F : TimeGroup G → ℂ) :
    spectralEnergy M (c • F) = ‖c‖ₑ ^ 2 * spectralEnergy M F := by
  rw [spectralEnergy_eq, spectralEnergy_eq, mul_left_comm (‖c‖ₑ ^ 2)]
  congr 1
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun ρ => ?_
  rw [mul_left_comm (‖c‖ₑ ^ 2), ← lintegral_const_mul' (‖c‖ₑ ^ 2) _ (by finiteness)]
  simp only [sample_smul, enorm_smul, mul_pow]

lemma spectralEnergy_mul_left (hF : Integrable F (kappa G)) (a : TimeGroup G) :
    spectralEnergy M (fun z => F (a * z)) = spectralEnergy M F := by
  have h (ρ : UDual G) (t : ℝ) : ‖sample (fun z => F (a * z)) ρ t‖ = ‖sample F ρ t‖ := by
    rw [sample_mul_left hF]
    exact Matrix.frobenius_norm_mul_unitary _ ((TimeMode.urep (ρ, t)).unitary a)
  simp only [spectralEnergy, hsSq_eq_norm_sq, h]

lemma spectralEnergy_mul_right (hF : Integrable F (kappa G)) (a : TimeGroup G) :
    spectralEnergy M (fun z => F (z * a)) = spectralEnergy M F := by
  have h (ρ : UDual G) (t : ℝ) : ‖sample (fun z => F (z * a)) ρ t‖ = ‖sample F ρ t‖ := by
    rw [sample_mul_right hF]
    exact Matrix.frobenius_norm_unitary_mul ((TimeMode.urep (ρ, t)).unitary a) _
  simp only [spectralEnergy, hsSq_eq_norm_sq, h]

end OAI.NumberTheory.Langlands.ArithmeticIntersections
