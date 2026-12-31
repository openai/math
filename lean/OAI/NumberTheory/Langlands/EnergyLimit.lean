module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.EnergyQuad
public import OAI.Analysis.Langlands.ConvDef
public import OAI.NumberTheory.Langlands.FourierDefs
import OAI.NumberTheory.Langlands.CompactFourierBasic
import OAI.NumberTheory.Langlands.Matrix.Frobenius
import OAI.Analysis.Langlands.Integral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleConv

/-!
# Spectral energy estimates and convergence
-/

public section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

open _root_.MeasureTheory Filter
open TimeGroup
open scoped ENNReal Topology ComplexConjugate Frobenius

namespace URep

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G]
  [MeasurableSpace G] [OpensMeasurableSpace G] {μ : Measure G} {f : G → ℂ}
  (X : URep G) (A : Matrix (Fin X.dim) (Fin X.dim) ℂ)

lemma norm_mul_fourier_le (hf : Integrable f μ) :
    ‖A * X.fourier μ f‖ ≤ (∫ x, ‖f x‖ ∂μ) * ‖A‖ := by
  rw [fourier, ← integral_matrix_mul_left (X.integrable_fourier hf), ← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards with x
  have e : ‖A * X.ρ x⁻¹‖ = ‖A‖ :=
    Matrix.frobenius_norm_mul_unitary A (X.unitary _)
  rw [Matrix.mul_smul, norm_smul, e]

lemma norm_fourier_mul_le (hf : Integrable f μ) :
    ‖X.fourier μ f * A‖ ≤ (∫ x, ‖f x‖ ∂μ) * ‖A‖ := by
  rw [fourier, ← integral_matrix_mul_right (X.integrable_fourier hf), ← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards with x
  have e : ‖X.ρ x⁻¹ * A‖ = ‖A‖ :=
    Matrix.frobenius_norm_unitary_mul (X.unitary _) A
  rw [Matrix.smul_mul, norm_smul, e]

end URep

namespace ArithmeticIntersections

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (M : UDual G → Measure ℝ)
  {F H : TimeGroup G → ℂ}

lemma norm_sample_mul_left (hF : Integrable F (kappa G)) (a : TimeGroup G)
    (ρ : UDual G) (t : ℝ) :
    ‖sample (fun z => F (a * z)) ρ t‖ = ‖sample F ρ t‖ := by
  rw [sample_mul_left hF]
  exact Matrix.frobenius_norm_mul_unitary _ ((TimeMode.urep (ρ,t)).unitary _)

lemma norm_sample_mul_right (hF : Integrable F (kappa G)) (a : TimeGroup G)
    (ρ : UDual G) (t : ℝ) :
    ‖sample (fun z => F (z * a)) ρ t‖ = ‖sample F ρ t‖ := by
  rw [sample_mul_right hF]
  exact Matrix.frobenius_norm_unitary_mul ((TimeMode.urep (ρ,t)).unitary _) _

lemma norm_sample_conj_inv (hF : Integrable F (kappa G)) (ρ : UDual G) (t : ℝ) :
    ‖sample (fun z => conj (F z⁻¹)) ρ t‖ = ‖sample F ρ t‖ := by
  rw [sample_conj_inv hF]
  exact Matrix.frobenius_norm_conjTranspose _

lemma spectralEnergy_conj_inv (hF : Integrable F (kappa G)) :
    spectralEnergy M (fun z => conj (F z⁻¹)) = spectralEnergy M F := by
  simp only [spectralEnergy, hsSq_eq_norm_sq, norm_sample_conj_inv hF]

lemma spectralEnergy_le_mul {c : ℝ}
    (h : ∀ ρ t, ‖sample F ρ t‖ ≤ c * ‖sample H ρ t‖) :
    spectralEnergy M F ≤ ENNReal.ofReal c ^ 2 * spectralEnergy M H := by
  rw [spectralEnergy_eq_lintegral, spectralEnergy_eq_lintegral,
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun i => ?_
  simp only [sampleCost_eq, ← ofReal_norm, ← mul_pow,
    ← ENNReal.ofReal_mul' (norm_nonneg _)]
  gcongr
  exact h _ _

section Conv

variable [MeasurableMul₂ (TimeGroup G)]

lemma norm_sample_measConv_le (μ : Measure (TimeGroup G)) [IsFiniteMeasure μ]
    (hF : Integrable F (kappa G)) (ρ : UDual G) (t : ℝ) :
    ‖sample (measConv μ F) ρ t‖ ≤ μ.real Set.univ * ‖sample F ρ t‖ := by
  rw [sample_measConv μ hF]
  have h := (TimeMode.urep (ρ,t)).norm_mul_fourier_le (sample F ρ t)
    (show Integrable (1 : TimeGroup G → ℂ) μ from integrable_const 1)
  simpa using! h

lemma spectralEnergy_measConv_le (μ : Measure (TimeGroup G)) [IsFiniteMeasure μ]
    (hF : Integrable F (kappa G)) :
    spectralEnergy M (measConv μ F) ≤ μ Set.univ ^ 2 * spectralEnergy M F := by
  simpa using spectralEnergy_le_mul M (norm_sample_measConv_le μ hF)

lemma norm_sample_mulConv_le_left
    (hF : Integrable F (kappa G)) (hH : Integrable H (kappa G)) (ρ : UDual G) (t : ℝ) :
    ‖sample (mulConv (kappa G) F H) ρ t‖ ≤
      (∫ z, ‖H z‖ ∂kappa G) * ‖sample F ρ t‖ := by
  rw [sample_mulConv hF hH, sample_eq_fourier hH]
  exact (TimeMode.urep (ρ,t)).norm_fourier_mul_le (sample F ρ t) hH

lemma norm_sample_mulConv_le_right
    (hF : Integrable F (kappa G)) (hH : Integrable H (kappa G)) (ρ : UDual G) (t : ℝ) :
    ‖sample (mulConv (kappa G) F H) ρ t‖ ≤
      (∫ z, ‖F z‖ ∂kappa G) * ‖sample H ρ t‖ := by
  rw [sample_mulConv hF hH, sample_eq_fourier hF]
  exact (TimeMode.urep (ρ,t)).norm_mul_fourier_le (sample H ρ t) hF

lemma spectralEnergy_mulConv_le_left
    (hF : Integrable F (kappa G)) (hH : Integrable H (kappa G)) :
    spectralEnergy M (mulConv (kappa G) F H) ≤
      ENNReal.ofReal (∫ z, ‖H z‖ ∂kappa G) ^ 2 * spectralEnergy M F :=
  spectralEnergy_le_mul M (norm_sample_mulConv_le_left hF hH)

lemma spectralEnergy_mulConv_le_right
    (hF : Integrable F (kappa G)) (hH : Integrable H (kappa G)) :
    spectralEnergy M (mulConv (kappa G) F H) ≤
      ENNReal.ofReal (∫ z, ‖F z‖ ∂kappa G) ^ 2 * spectralEnergy M H :=
  spectralEnergy_le_mul M (norm_sample_mulConv_le_right hF hH)

end Conv

variable {ι : Type*} {l : Filter ι} {f : ι → TimeGroup G → ℂ}

lemma tendsto_sampleCost
    (ht : ∀ ρ t, Tendsto (fun n => sample (f n) ρ t) l (𝓝 (sample F ρ t)))
    (i : Σ _ : UDual G, ℝ) :
    Tendsto (fun n => sampleCost (f n) i) l (𝓝 (sampleCost F i)) := by
  simp only [sampleCost, hsSq_eq_norm_sq]
  exact ENNReal.tendsto_ofReal ((ht i.1 i.2).norm.pow 2)

lemma tendsto_sample (hf : ∀ n, Integrable (f n) (kappa G))
    (hF : Integrable F (kappa G))
    (ht : Tendsto (fun n => ∫ z, ‖f n z - F z‖ ∂kappa G) l (𝓝 0))
    (ρ : UDual G) (t : ℝ) :
    Tendsto (fun n => sample (f n) ρ t) l (𝓝 (sample F ρ t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) (fun n => dist_sample_le (hf n) hF ρ t)
  simpa only [dist_eq_norm_sub, zero_mul] using ht.mul_const (Real.sqrt ρ.dim)

variable [l.IsCountablyGenerated]

lemma spectralEnergy_le_liminf [l.NeBot] (hf : ∀ n, Integrable (f n) (kappa G))
    (ht : ∀ ρ t, Tendsto (fun n => sample (f n) ρ t) l (𝓝 (sample F ρ t))) :
    spectralEnergy M F ≤ liminf (fun n => spectralEnergy M (f n)) l := by
  simp only [spectralEnergy_eq_lintegral]
  refine le_trans ?_ (lintegral_liminf_le (fun n => measurable_sampleCost (hf n)))
  exact lintegral_mono (fun i => (tendsto_sampleCost ht i).liminf_eq.ge)

lemma spectralEnergy_lsc [l.NeBot] (hf : ∀ n, Integrable (f n) (kappa G))
    (hF : Integrable F (kappa G))
    (ht : Tendsto (fun n => ∫ z, ‖f n z - F z‖ ∂kappa G) l (𝓝 0)) :
    spectralEnergy M F ≤ liminf (fun n => spectralEnergy M (f n)) l :=
  spectralEnergy_le_liminf M hf (tendsto_sample hf hF ht)

lemma tendsto_spectralEnergy_of_dominated (hf : ∀ n, Integrable (f n) (kappa G))
    (ht : ∀ ρ t, Tendsto (fun n => sample (f n) ρ t) l (𝓝 (sample F ρ t)))
    (hH : spectralEnergy M H ≠ ∞)
    (hb : ∀ n ρ t, ‖sample (f n) ρ t‖ ≤ ‖sample H ρ t‖) :
    Tendsto (fun n => spectralEnergy M (f n)) l (𝓝 (spectralEnergy M F)) := by
  simp only [spectralEnergy_eq_lintegral] at hH ⊢
  refine tendsto_lintegral_filter_of_dominated_convergence (sampleCost H)
    (Eventually.of_forall fun n => measurable_sampleCost (hf n))
    (Eventually.of_forall (fun n => Eventually.of_forall (fun i => ?_))) hH
    (Eventually.of_forall (tendsto_sampleCost ht))
  simp only [sampleCost_eq, ← ofReal_norm]
  gcongr
  exact hb _ _ _

end ArithmeticIntersections

end OAI.NumberTheory.Langlands
