module

public import OAI.NumberTheory.Langlands.CompactFourierBasic
public import OAI.Analysis.Langlands.ConvDef
import OAI.Analysis.Langlands.Integral
import OAI.MeasureTheory.Langlands.ProductOrZero

/-!
# Fourier coefficients of convolutions
-/

public section

open OAI.Analysis.Langlands OAI.MeasureTheory.Langlands

open MeasureTheory
open scoped Frobenius

namespace OAI.NumberTheory.Langlands.URep

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [ContinuousInv G] (X : URep G)
  {μ : Measure G} [SFinite μ]

section integral

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν] {f : α → G → ℂ}

omit [SFinite μ] [SFinite ν] in
private lemma integrable_aux (hf : Integrable (Function.uncurry f) (prodOrZero ν μ)) :
    Integrable (Function.uncurry fun a g => f a g • X.ρ g⁻¹) (prodOrZero ν μ) :=
  hf.smul_bdd (√X.dim)
    ((X.continuous_ρ.comp continuous_inv).stronglyMeasurable.comp_measurable
      measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun p => (X.frobenius_ρ p.2⁻¹).le)

variable (hf : Integrable (Function.uncurry f) (ν.prod μ))
include hf

omit [SFinite ν] in
private lemma integrable_aux_of_sFinite :
    Integrable (Function.uncurry fun a g => f a g • X.ρ g⁻¹) (ν.prod μ) := by
  rw [← prodOrZero_eq_prod] at hf ⊢
  exact X.integrable_aux hf

lemma fourier_integral :
    X.fourier μ (fun g => ∫ a, f a g ∂ν) = ∫ a, X.fourier μ (f a) ∂ν := by
  unfold fourier
  rw [integral_integral_swap (X.integrable_aux_of_sFinite hf)]
  simp only [integral_smul_const]

omit [SFinite ν] in
lemma integrable_fourier_fun :
    Integrable (fun a => X.fourier μ (f a)) ν :=
  (X.integrable_aux_of_sFinite hf).integral_prod_left

end integral

variable [MeasurableMul₂ G] [μ.IsMulLeftInvariant] {f h : G → ℂ}

lemma fourier_mulConv {ν : Measure G} [SFinite ν] (hf : Integrable f ν)
    (hh : Integrable h μ) :
    X.fourier μ (mulConv ν f h) = X.fourier μ h * X.fourier ν f := by
  have hi : Integrable (Function.uncurry fun y x => f y * h (y⁻¹ * x)) (ν.prod μ) :=
    (measurePreserving_prod_inv_mul ν μ).integrable_comp_of_integrable (hf.mul_prod hh)
  unfold mulConv
  rw [X.fourier_integral hi]
  conv_rhs => arg 2; unfold fourier
  rw [← integral_matrix_mul_left (X.integrable_fourier hf)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change X.fourier μ (f y • (fun x => h (y⁻¹ * x))) = _
  rw [fourier_smul, X.fourier_mul_left hh, ← mul_smul_comm]

lemma fourier_measConv (ν : Measure G) [IsFiniteMeasure ν] (hf : Integrable f μ) :
    X.fourier μ (measConv ν f) = X.fourier μ f * X.fourier ν 1 := by
  have h : measConv ν f = mulConv ν 1 f := by ext; simp [measConv, mulConv]
  rw [h]
  exact X.fourier_mulConv (integrable_const 1) hf

end OAI.NumberTheory.Langlands.URep

namespace OAI.NumberTheory.Langlands.UDual

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (X : UDual G)

lemma fourier_integral {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    {f : α → G → ℂ} (hf : Integrable (Function.uncurry f) (ν.prod (haarProb G))) :
    X.fourier (fun g => ∫ a, f a g ∂ν) = ∫ a, X.fourier (f a) ∂ν :=
  X.urep.fourier_integral hf

lemma fourier_mulConv [MeasurableMul₂ G] {f h : G → ℂ} (hf : Integrable f (haarProb G))
    (hh : Integrable h (haarProb G)) :
    X.fourier (mulConv (haarProb G) f h) = X.fourier h * X.fourier f :=
  X.urep.fourier_mulConv hf hh

end OAI.NumberTheory.Langlands.UDual
