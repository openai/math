module

public import OAI.NumberTheory.Langlands.FourierDefs
import OAI.Analysis.Langlands.Integral

/-!
# Basics of unitary Fourier coefficients
-/

public section

open MeasureTheory Filter
open scoped OAI.Analysis.Langlands.Frobenius Matrix ComplexConjugate

namespace OAI.NumberTheory.Langlands.URep

open Analysis.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] (X : URep G)

lemma frobenius_ρ (g : G) : ‖X.ρ g‖ = √X.dim := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  simp only [Real.rpow_ofNat]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast]
  simp only [← Complex.mul_conj']
  change Matrix.trace (X.ρ g * star (X.ρ g)) = _
  rw [(X.unitary g).2, Matrix.trace_one, Fintype.card_fin]

variable [MeasurableSpace G] {μ : Measure G} {f h : G → ℂ}

lemma fourier_congr (hfh : f =ᵐ[μ] h) : X.fourier μ f = X.fourier μ h := by
  apply integral_congr_ae
  filter_upwards [hfh] with g hg
  rw [hg]

@[simp]
lemma fourier_zero (μ : Measure G) : X.fourier μ 0 = 0 := by
  simp [fourier]

lemma fourier_neg (μ : Measure G) (f : G → ℂ) :
    X.fourier μ (-f) = -X.fourier μ f := by
  simp [fourier, integral_neg]

lemma fourier_smul (μ : Measure G) (c : ℂ) (f : G → ℂ) :
    X.fourier μ (c • f) = c • X.fourier μ f := by
  simp only [fourier, Pi.smul_apply, smul_eq_mul, mul_smul, integral_smul]

lemma norm_fourier_le (μ : Measure G) (f : G → ℂ) :
    ‖X.fourier μ f‖ ≤ (∫ g, ‖f g‖ ∂μ) * √X.dim := by
  unfold fourier
  apply (norm_integral_le_integral_norm _).trans_eq
  simp only [norm_smul, frobenius_ρ, integral_mul_const]

variable [OpensMeasurableSpace G] [ContinuousInv G]

lemma integrable_fourier (hf : Integrable f μ) :
    Integrable (fun g => f g • X.ρ g⁻¹) μ :=
  hf.smul_bdd (√X.dim) (X.continuous_ρ.comp continuous_inv).aestronglyMeasurable
    (ae_of_all _ fun g => (X.frobenius_ρ g⁻¹).le)

lemma fourier_apply (hf : Integrable f μ) (i j) :
    X.fourier μ f i j = ∫ g, f g * X.ρ g⁻¹ i j ∂μ :=
  (integral_matrix_entry (X.integrable_fourier hf) i j).symm

lemma fourier_add (hf : Integrable f μ) (hh : Integrable h μ) :
    X.fourier μ (f + h) = X.fourier μ f + X.fourier μ h := by
  simp only [fourier, Pi.add_apply, add_smul]
  exact integral_add (X.integrable_fourier hf) (X.integrable_fourier hh)

lemma fourier_sub (hf : Integrable f μ) (hh : Integrable h μ) :
    X.fourier μ (f - h) = X.fourier μ f - X.fourier μ h := by
  rw [sub_eq_add_neg, X.fourier_add hf hh.neg, fourier_neg, sub_eq_add_neg]

lemma fourier_sum {ι : Type*} {s : Finset ι} {f : ι → G → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    X.fourier μ (∑ i ∈ s, f i) = ∑ i ∈ s, X.fourier μ (f i) := by
  simp only [fourier, Finset.sum_apply, Finset.sum_smul]
  exact integral_finsetSum s fun i hi => X.integrable_fourier (hf i hi)

lemma fourier_mul_left [MeasurableMul G] [μ.IsMulLeftInvariant]
    (hf : Integrable f μ) (a : G) :
    X.fourier μ (fun g => f (a * g)) = X.fourier μ f * X.ρ a := by
  unfold fourier
  rw [← integral_matrix_mul_right (X.integrable_fourier hf),
    ← integral_mul_left_eq_self (fun g => f (a * g) • X.ρ g⁻¹) a⁻¹]
  simp only [mul_inv_cancel_left, mul_inv_rev, inv_inv, map_mul, smul_mul_assoc]

lemma fourier_mul_right [MeasurableMul G] [μ.IsMulRightInvariant]
    (hf : Integrable f μ) (a : G) :
    X.fourier μ (fun g => f (g * a)) = X.ρ a * X.fourier μ f := by
  unfold fourier
  rw [← integral_matrix_mul_left (X.integrable_fourier hf),
    ← integral_mul_right_eq_self (fun g => f (g * a) • X.ρ g⁻¹) a⁻¹]
  simp only [inv_mul_cancel_right, mul_inv_rev, inv_inv, map_mul, mul_smul_comm]

lemma fourier_conj_inv [MeasurableInv G] [μ.IsInvInvariant] (hf : Integrable f μ) :
    X.fourier μ (fun g => conj (f g⁻¹)) = (X.fourier μ f)ᴴ := by
  have hi : Integrable (fun g => conj (f g⁻¹)) μ :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hf.comp_inv
  ext i j
  rw [X.fourier_apply hi, Matrix.conjTranspose_apply, Complex.star_def, X.fourier_apply hf,
    ← integral_conj, ← integral_inv_eq_self]
  simp only [inv_inv, map_mul, X.ρ_inv, Matrix.conjTranspose_apply, Complex.star_def,
    starRingEnd_self_apply]

lemma dist_fourier_le (hf : Integrable f μ) (hh : Integrable h μ) :
    dist (X.fourier μ f) (X.fourier μ h) ≤ (∫ g, dist (f g) (h g) ∂μ) * √X.dim := by
  simp only [dist_eq_norm_sub, ← X.fourier_sub hf hh]
  exact X.norm_fourier_le _ _

lemma fourier_intertwines (Y : URep G)
    {A : Matrix (Fin Y.dim) (Fin X.dim) ℂ}
    (hA : ∀ g, A * X.ρ g = Y.ρ g * A) (hf : Integrable f μ) :
    A * X.fourier μ f = Y.fourier μ f * A := by
  unfold fourier
  rw [← integral_matrix_mul_left (X.integrable_fourier hf),
    ← integral_matrix_mul_right (Y.integrable_fourier hf)]
  simp only [Matrix.mul_smul, Matrix.smul_mul, hA]

end OAI.NumberTheory.Langlands.URep

namespace OAI.NumberTheory.Langlands.UDual

open MeasureTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (X : UDual G) {f h : G → ℂ}

lemma fourier_congr (hfh : f =ᵐ[haarProb G] h) : X.fourier f = X.fourier h :=
  X.urep.fourier_congr hfh

@[simp]
lemma fourier_zero : X.fourier 0 = 0 :=
  X.urep.fourier_zero _

lemma fourier_neg (f : G → ℂ) :
    X.fourier (-f) = -X.fourier f :=
  X.urep.fourier_neg _ _

lemma fourier_smul (c : ℂ) (f : G → ℂ) :
    X.fourier (c • f) = c • X.fourier f :=
  X.urep.fourier_smul _ _ _

lemma norm_fourier_le (f : G → ℂ) :
    ‖X.fourier f‖ ≤ (∫ g, ‖f g‖ ∂haarProb G) * √X.dim :=
  X.urep.norm_fourier_le _ _

lemma fourier_apply (hf : Integrable f (haarProb G)) (i j) :
    X.fourier f i j = ∫ g, f g * X.ρ g⁻¹ i j ∂haarProb G :=
  X.urep.fourier_apply hf i j

lemma fourier_add (hf : Integrable f (haarProb G)) (hh : Integrable h (haarProb G)) :
    X.fourier (f + h) = X.fourier f + X.fourier h :=
  X.urep.fourier_add hf hh

lemma fourier_sub (hf : Integrable f (haarProb G)) (hh : Integrable h (haarProb G)) :
    X.fourier (f - h) = X.fourier f - X.fourier h :=
  X.urep.fourier_sub hf hh

lemma fourier_sum {ι : Type*} {s : Finset ι} {f : ι → G → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) (haarProb G)) :
    X.fourier (∑ i ∈ s, f i) = ∑ i ∈ s, X.fourier (f i) :=
  X.urep.fourier_sum hf

lemma fourier_mul_left (hf : Integrable f (haarProb G)) (a : G) :
    X.fourier (fun g => f (a * g)) = X.fourier f * X.ρ a :=
  X.urep.fourier_mul_left hf a

lemma fourier_mul_right (hf : Integrable f (haarProb G)) (a : G) :
    X.fourier (fun g => f (g * a)) = X.ρ a * X.fourier f :=
  X.urep.fourier_mul_right hf a

lemma fourier_conj_inv (hf : Integrable f (haarProb G)) :
    X.fourier (fun g => conj (f g⁻¹)) = (X.fourier f)ᴴ :=
  X.urep.fourier_conj_inv hf

lemma _root_.OAI.NumberTheory.Langlands.integrable_haarProb_continuous {E : Type*} [NormedAddCommGroup E]
    {f : G → E} (hf : Continuous f) :
    Integrable f (haarProb G) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma fourier_sum_continuous {ι : Type*} (s : Finset ι) (f : ι → C(G, ℂ)) :
    X.fourier (∑ i ∈ s, f i : C(G, ℂ)) = ∑ i ∈ s, X.fourier (f i) := by
  rw [ContinuousMap.coe_sum]
  exact X.fourier_sum fun i _ => integrable_haarProb_continuous (f i).continuous

lemma norm_fourier_le_of_continuous (f : C(G, ℂ)) :
    ‖X.fourier f‖ ≤ √X.dim * ‖f‖ := by
  rw [mul_comm]
  apply (X.norm_fourier_le f).trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  calc
    _ ≤ ∫ _g, ‖f‖ ∂haarProb G :=
      integral_mono_of_nonneg (ae_of_all _ fun g => norm_nonneg _) (integrable_const _)
        (ae_of_all _ f.norm_coe_le_norm)
    _ = ‖f‖ := by simp

/-- Fourier coefficient as a continuous linear map on continuous functions. -/
@[expose] noncomputable def fourierCLM : C(G, ℂ) →L[ℂ] X.Mat :=
  LinearMap.mkContinuous
    { toFun := fun f => X.fourier f
      map_add' := fun f g => X.fourier_add (integrable_haarProb_continuous f.continuous)
        (integrable_haarProb_continuous g.continuous)
      map_smul' := fun c f => X.fourier_smul c f }
    _ X.norm_fourier_le_of_continuous

lemma fourierCLM_apply (f : C(G, ℂ)) : X.fourierCLM f = X.fourier f := rfl

end OAI.NumberTheory.Langlands.UDual
