module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectralEnergy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraDefs
public import OAI.Analysis.Langlands.Frobenius
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sigma
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraSample

/-!
# Quadratic spectral energy

Integrate over the sigma space of modes all at once. No countability assumptions needed
here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory
open Filter TimeGroup
open scoped ENNReal Real Analysis.Langlands.Frobenius

section Matrix

variable {ι : Type*} [Fintype ι] (A B C : Matrix ι ι ℂ)

lemma hsSq_nonneg : 0 ≤ hsSq A := by
  unfold hsSq
  positivity

lemma ofReal_hsSq : ENNReal.ofReal (hsSq A) = ‖A‖ₑ^2 := by
  rw [hsSq_eq_norm_sq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma hsSq_parallelogram :
    hsSq (A+B) + hsSq (A-B) = 2 * (hsSq A + hsSq B) := by
  simp only [hsSq, Matrix.add_apply, Matrix.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum,
    parallelogram_law_with_norm ℝ]

lemma hsSq_cube :
    hsSq (A+B+C) + (hsSq A + hsSq B + hsSq C) =
      hsSq (A+B) + hsSq (A+C) + hsSq (B+C) := by
  have e (x y z : ℂ) :
      ‖x+y+z‖^2 + (‖x‖^2 + ‖y‖^2 + ‖z‖^2) =
      ‖x+y‖^2 + ‖x+z‖^2 + ‖y+z‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  simp only [hsSq, Matrix.add_apply, ← Finset.sum_add_distrib, e]

end Matrix

variable {G : Type*} [Group G] [TopologicalSpace G]
  (M : UDual G → Measure ℝ)

/-- The measure on mode-frequency space, including the global energy factor. -/
def sampleMass : Measure (Σ _ : UDual G, ℝ) :=
  ENNReal.ofReal (1 / (4 * π)) • Measure.sum (fun ρ =>
    (ρ.dim : ℝ≥0∞) • (M ρ).map (Sigma.mk ρ))

lemma lintegral_sampleMass (f : (Σ _ : UDual G, ℝ) → ℝ≥0∞) :
    ∫⁻ i, f i ∂sampleMass M =
    ENNReal.ofReal (1 / (4 * π)) *
      ∑' ρ : UDual G, (ρ.dim : ℝ≥0∞) * ∫⁻ t, f ⟨ρ, t⟩ ∂M ρ := by
  simp only [sampleMass, lintegral_smul_measure, lintegral_sum_measure,
    (embedding_sigmaMk _).lintegral_map, smul_eq_mul]

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {F H J : TimeGroup G → ℂ}

/-- Energy integrand. -/
def sampleCost (F : TimeGroup G → ℂ) (i : Σ _ : UDual G, ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (hsSq (sample F i.1 i.2))

lemma sampleCost_eq (F : TimeGroup G → ℂ) (i : Σ _ : UDual G, ℝ) :
    sampleCost F i = ‖sample F i.1 i.2‖ₑ^2 :=
  ofReal_hsSq _

lemma spectralEnergy_eq_lintegral (F : TimeGroup G → ℂ) :
    spectralEnergy M F = ∫⁻ i, sampleCost F i ∂sampleMass M :=
  (lintegral_sampleMass M (sampleCost F)).symm

lemma measurable_sampleCost (hF : Integrable F (kappa G)) : Measurable (sampleCost F) := by
  refine measurable_sigma.mpr fun ρ => ?_
  simp only [sampleCost_eq]
  exact (continuous_sample hF ρ).enorm.measurable.pow_const 2

@[simp] lemma spectralEnergy_neg (F : TimeGroup G → ℂ) :
    spectralEnergy M (-F) = spectralEnergy M F := by
  simp [spectralEnergy_eq_lintegral, sampleCost_eq, sample_neg]

lemma sampleCost_parallelogram (hF : Integrable F (kappa G)) (hH : Integrable H (kappa G))
    (i : Σ _ : UDual G, ℝ) :
    sampleCost (F+H) i + sampleCost (F-H) i = 2 * (sampleCost F i + sampleCost H i) := by
  unfold sampleCost
  rw [← ENNReal.ofReal_add (hsSq_nonneg _) (hsSq_nonneg _),
    ← ENNReal.ofReal_add (hsSq_nonneg _) (hsSq_nonneg _),
    sample_add hF hH, sample_sub hF hH, hsSq_parallelogram,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

lemma spectralEnergy_parallelogram (hF : Integrable F (kappa G)) (hH : Integrable H (kappa G)) :
    spectralEnergy M (F+H) + spectralEnergy M (F-H) =
    2 * (spectralEnergy M F + spectralEnergy M H) := by
  simp only [spectralEnergy_eq_lintegral]
  rw [← lintegral_add_left (measurable_sampleCost (hF.add hH)),
    ← lintegral_add_left (measurable_sampleCost hF)]
  simp_rw [sampleCost_parallelogram hF hH]
  exact lintegral_const_mul' _ _ (by finiteness)

lemma spectralEnergy_add_ne_top (hF : Integrable F (kappa G)) (hH : Integrable H (kappa G))
    (hF' : spectralEnergy M F ≠ ∞) (hH' : spectralEnergy M H ≠ ∞) :
    spectralEnergy M (F+H) ≠ ∞ :=
  (ENNReal.add_ne_top.mp (by rw [spectralEnergy_parallelogram M hF hH]; finiteness)).1

lemma spectralEnergy_sub_ne_top (hF : Integrable F (kappa G)) (hH : Integrable H (kappa G))
    (hF' : spectralEnergy M F ≠ ∞) (hH' : spectralEnergy M H ≠ ∞) :
    spectralEnergy M (F-H) ≠ ∞ :=
  (ENNReal.add_ne_top.mp (by rw [spectralEnergy_parallelogram M hF hH]; finiteness)).2

lemma sampleCost_cube (hF : Integrable F (kappa G)) (hH : Integrable H (kappa G))
    (hJ : Integrable J (kappa G)) (i : Σ _ : UDual G, ℝ) :
    sampleCost (F+H+J) i + (sampleCost F i + sampleCost H i + sampleCost J i) =
    sampleCost (F+H) i + sampleCost (F+J) i + sampleCost (H+J) i := by
  unfold sampleCost
  rw [sample_add (hF.add hH) hJ, sample_add hF hH, sample_add hF hJ, sample_add hH hJ]
  rw [← ENNReal.ofReal_add (hsSq_nonneg _) (hsSq_nonneg _),
    ← ENNReal.ofReal_add (hsSq_nonneg _) (hsSq_nonneg _)]
  have h (A : Matrix (Fin i.1.dim) (Fin i.1.dim) ℂ) := hsSq_nonneg A
  rw [← ENNReal.ofReal_add (add_nonneg (h _) (h _)) (h _),
    ← ENNReal.ofReal_add (add_nonneg (h _) (h _)) (h _),
    ← ENNReal.ofReal_add (h _) (add_nonneg (add_nonneg (h _) (h _)) (h _)),
    hsSq_cube]

lemma spectralEnergy_cube (hF : Integrable F (kappa G)) (hH : Integrable H (kappa G))
    (hJ : Integrable J (kappa G)) :
    spectralEnergy M (F+H+J) + (spectralEnergy M F + spectralEnergy M H + spectralEnergy M J) =
    spectralEnergy M (F+H) + spectralEnergy M (F+J) + spectralEnergy M (H+J) := by
  simp only [spectralEnergy_eq_lintegral]
  rw [← lintegral_add_left (measurable_sampleCost hF),
    ← lintegral_add_right _ (measurable_sampleCost hJ),
    ← lintegral_add_left (measurable_sampleCost ((hF.add hH).add hJ)),
    ← lintegral_add_left (measurable_sampleCost (hF.add hH)),
    ← lintegral_add_right _ (measurable_sampleCost (hH.add hJ))]
  simp only [sampleCost_cube hF hH hJ]

lemma spectralEnergy_rpow_eq (F : TimeGroup G → ℂ) :
    spectralEnergy M F ^ (1 / 2 : ℝ) =
    eLpNorm' (fun i => ‖sample F i.1 i.2‖) 2 (sampleMass M) := by
  rw [spectralEnergy_eq_lintegral, eLpNorm']
  simp [sampleCost_eq]

lemma spectralEnergy_rpow_add_le (hF : Integrable F (kappa G)) (hH : Integrable H (kappa G)) :
    spectralEnergy M (F+H) ^ (1 / 2 : ℝ) ≤
    spectralEnergy M F ^ (1 / 2 : ℝ) + spectralEnergy M H ^ (1 / 2 : ℝ) := by
  have hm {J} (hJ : Integrable J (kappa G)) :
      AEStronglyMeasurable (fun i => ‖sample J i.1 i.2‖) (sampleMass M) :=
    (measurable_sigma.mpr fun ρ => (continuous_sample hJ ρ).norm.measurable).aestronglyMeasurable
  have he {J} (hJ : Integrable J (kappa G)) :=
    eLpNorm_eq_eLpNorm' (p := 2) (by norm_num) (by finiteness) (hm hJ)
  simp only [ENNReal.toReal_ofNat] at he
  simp only [spectralEnergy_rpow_eq]
  rw [← he hF, ← he hH, ← he (hF.add hH)]
  refine le_trans (eLpNorm_mono_real (hm (hF.add hH)) (fun i => ?_)) (eLpNorm_add_le (by norm_num))
  rw [norm_norm, sample_add hF hH]
  exact norm_add_le _ _

end OAI.NumberTheory.Langlands.ArithmeticIntersections
