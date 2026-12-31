module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraDefs
public import OAI.NumberTheory.Langlands.TimeMode.Mode
public import OAI.NumberTheory.Langlands.FourierDefs
import OAI.NumberTheory.Langlands.CompactFourierBasic
import OAI.Analysis.Langlands.Integral
import OAI.Analysis.Langlands.AngularFourierInversion

/-!
# Basic Fourier sample identities
-/

public section

open MeasureTheory Multiplicative
open scoped Matrix ComplexConjugate OAI.Analysis.Langlands.Frobenius

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands MeasureTheory.Langlands Langlands

open Langlands.TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {F H : TimeGroup G → ℂ}

lemma sample_apply (F : TimeGroup G → ℂ) (ρ : UDual G) (t : ℝ) (i j) :
    sample F ρ t i j = ∫ z, F z * ρ.ρ z.2⁻¹ i j * timeChar t z.1 ∂kappa G := rfl

lemma sample_eq_fourier (hF : Integrable F (kappa G)) (ρ : UDual G) (t : ℝ) :
    sample F ρ t = (TimeMode.urep (ρ, t)).fourier (kappa G) F := by
  ext i j
  rw [sample_apply, URep.fourier_apply _ hF]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change _ = F z * TimeMode.ρ (ρ, t) z⁻¹ i j
  erw [TimeMode.ρ_apply, Prod.fst_inv, Prod.snd_inv, timeChar_inv]
  simp only [neg_neg, Matrix.smul_apply, smul_eq_mul]
  ac_rfl

lemma sample_eq_integral (hF : Integrable F (kappa G)) (ρ : UDual G) (t : ℝ) :
    sample F ρ t = ∫ z, F z • TimeMode.ρ (ρ, t) z⁻¹ ∂kappa G :=
  sample_eq_fourier hF ρ t

lemma sample_congr (h : F =ᵐ[kappa G] H) (ρ : UDual G) (t : ℝ) :
    sample F ρ t = sample H ρ t := by
  ext i j
  rw [sample_apply, sample_apply]
  apply integral_congr_ae
  filter_upwards [h] with z hz
  rw [hz]

@[simp] lemma sample_zero (ρ : UDual G) (t : ℝ) :
    sample 0 ρ t = 0 := by
  ext; simp [sample_apply]

lemma sample_neg (F : TimeGroup G → ℂ) (ρ : UDual G) (t : ℝ) :
    sample (-F) ρ t = -sample F ρ t := by
  ext; simp [sample_apply, integral_neg]

lemma sample_smul (c : ℂ) (F : TimeGroup G → ℂ) (ρ : UDual G) (t : ℝ) :
    sample (c • F) ρ t = c • sample F ρ t := by
  ext
  simp only [sample_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
    integral_const_mul]

lemma sample_add (hF : Integrable F (kappa G)) (hH : Integrable H (kappa G)) (ρ : UDual G)
    (t : ℝ) :
    sample (F + H) ρ t = sample F ρ t + sample H ρ t := by
  rw [sample_eq_fourier (hF.add hH), sample_eq_fourier hF, sample_eq_fourier hH]
  exact URep.fourier_add _ hF hH

lemma sample_sub (hF : Integrable F (kappa G)) (hH : Integrable H (kappa G)) (ρ : UDual G)
    (t : ℝ) :
    sample (F - H) ρ t = sample F ρ t - sample H ρ t := by
  rw [sub_eq_add_neg, sample_add hF hH.neg, sample_neg, sub_eq_add_neg]

lemma sample_sum {ι : Type*} {s : Finset ι} {f : ι → TimeGroup G → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) (kappa G)) (ρ : UDual G) (t : ℝ) :
    sample (∑ i ∈ s, f i) ρ t = ∑ i ∈ s, sample (f i) ρ t := by
  rw [sample_eq_fourier (integrable_finsetSum' s hf), URep.fourier_sum _ hf]
  exact Finset.sum_congr rfl fun i hi => (sample_eq_fourier (hf i hi) ρ t).symm

lemma sample_mul_left (hF : Integrable F (kappa G)) (a : TimeGroup G) (ρ : UDual G) (t : ℝ) :
    sample (fun z => F (a * z)) ρ t = sample F ρ t * TimeMode.ρ (ρ, t) a := by
  rw [sample_eq_fourier (hF.comp_mul_left a), sample_eq_fourier hF]
  exact URep.fourier_mul_left _ hF a

lemma sample_mul_right (hF : Integrable F (kappa G)) (a : TimeGroup G) (ρ : UDual G) (t : ℝ) :
    sample (fun z => F (z * a)) ρ t = TimeMode.ρ (ρ, t) a * sample F ρ t := by
  rw [sample_eq_fourier (hF.comp_mul_right a), sample_eq_fourier hF]
  exact URep.fourier_mul_right _ hF a

lemma sample_conj_inv (hF : Integrable F (kappa G)) (ρ : UDual G) (t : ℝ) :
    sample (fun z => conj (F z⁻¹)) ρ t = (sample F ρ t)ᴴ := by
  have hi : Integrable (fun z => conj (F z⁻¹)) (kappa G) :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hF.comp_inv
  rw [sample_eq_fourier hi, sample_eq_fourier hF, URep.fourier_conj_inv _ hF]

lemma norm_sample_le (hF : Integrable F (kappa G)) (ρ : UDual G) (t : ℝ) :
    ‖sample F ρ t‖ ≤ (∫ z, ‖F z‖ ∂kappa G) * √ρ.dim := by
  rw [sample_eq_fourier hF]
  exact URep.norm_fourier_le _ _ _

lemma dist_sample_le (hF : Integrable F (kappa G)) (hH : Integrable H (kappa G))
    (ρ : UDual G) (t : ℝ) :
    dist (sample F ρ t) (sample H ρ t) ≤ (∫ z, dist (F z) (H z) ∂kappa G) * √ρ.dim := by
  rw [sample_eq_fourier hF, sample_eq_fourier hH]
  exact URep.dist_fourier_le _ hF hH

set_option backward.isDefEq.respectTransparency.types false in
lemma sample_eq_angFT (hF : Integrable F (kappa G)) (ρ : UDual G) (t : ℝ) :
    sample F ρ t = angFT (fun x => ρ.fourier (fun g => F (ofAdd x, g))) t := by
  have hi : Integrable (fun z => F z • TimeMode.ρ (ρ, t) z⁻¹) (volume.prod (haarProb G)) :=
    URep.integrable_fourier _ hF
  rw [sample_eq_integral hF, kappa, integral_prod _ hi]
  change _ = ∫ x : Multiplicative ℝ, timeChar t x • ρ.fourier (fun g => F (x, g))
  simp only [UDual.fourier, URep.fourier, TimeMode.ρ_apply, Prod.fst_inv, Prod.snd_inv,
    timeChar_inv, neg_neg, ← integral_smul]
  simp only [smul_comm (timeChar t _)]

lemma continuous_sample (hF : Integrable F (kappa G)) (ρ : UDual G) :
    Continuous (sample F ρ) := by
  rw [funext (sample_eq_angFT hF ρ)]
  exact continuous_angFT _

lemma sample_sep {f : ℝ → ℂ} {g : G → ℂ} (hf : Integrable f) (hg : Integrable g (haarProb G))
    (ρ : UDual G) (t : ℝ) :
    sample (fun z => f z.1.toAdd * g z.2) ρ t = angFT f t • ρ.fourier g := by
  have h : Integrable (fun z : TimeGroup G => f z.1.toAdd * g z.2) (kappa G) :=
    (show Integrable (fun x : Multiplicative ℝ => f x.toAdd) volume from hf).mul_prod hg
  rw [sample_eq_angFT h]
  change angFT (fun x => ρ.fourier (f x • g)) t = _
  simp only [UDual.fourier_smul, angFT, laplace, ← integral_smul_const, smul_eq_mul, mul_smul]
  -- `angFT` uses the real action via complex, defeq here to the usual one.
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma integrable_label_fourier (hF : Integrable F (kappa G)) (ρ : UDual G) :
    Integrable (fun x : ℝ => ρ.fourier (fun g => F (ofAdd x, g))) := by
  have hi : Integrable (fun z => F z • TimeMode.ρ (ρ, 0) z⁻¹) (volume.prod (haarProb G)) :=
    URep.integrable_fourier _ hF
  simp only [TimeMode.ρ_apply, neg_zero, timeChar_zero_apply, one_smul, Prod.snd_inv] at hi
  exact hi.integral_prod_left

lemma sample_apply_eq_angFT (hF : Integrable F (kappa G)) (ρ : UDual G) (t : ℝ) (i j) :
    sample F ρ t i j = angFT (fun x => ρ.fourier (fun g => F (ofAdd x, g)) i j) t := by
  have hi : Integrable (fun x => timeChar t (ofAdd x) • ρ.fourier (fun g => F (ofAdd x, g))) :=
    (integrable_label_fourier hF ρ).bdd_smul 1
      ((timeChar t).continuous.comp continuous_id'.ofAdd).aestronglyMeasurable
      (ae_of_all _ fun x => (norm_timeChar _ _).le)
  rw [sample_eq_angFT hF]
  exact (integral_matrix_entry hi i j).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections
