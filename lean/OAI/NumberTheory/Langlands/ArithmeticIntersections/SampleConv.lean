module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraSample
public import OAI.Analysis.Langlands.ConvDef
import OAI.NumberTheory.Langlands.FourierConv

/-!
# Samples of convolutions
-/

public section

open MeasureTheory Multiplicative
open scoped Matrix ComplexConjugate OAI.Analysis.Langlands.Frobenius

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {F H : TimeGroup G → ℂ}

lemma sample_integral {α : Type*} [MeasurableSpace α] {ν : Measure α} [SFinite ν]
    {f : α → TimeGroup G → ℂ} (hf : Integrable (Function.uncurry f) (ν.prod (kappa G)))
    (ρ : UDual G) (t : ℝ) :
    sample (fun z => ∫ a, f a z ∂ν) ρ t = ∫ a, sample (f a) ρ t ∂ν := by
  have hi : Integrable (fun z => ∫ a, f a z ∂ν) (kappa G) := hf.integral_prod_right
  rw [sample_eq_fourier hi, URep.fourier_integral _ hf]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with a ha
  exact (sample_eq_fourier ha ρ t).symm

variable [MeasurableMul₂ (TimeGroup G)]

lemma sample_mulConv (hF : Integrable F (kappa G)) (hH : Integrable H (kappa G)) (ρ : UDual G)
    (t : ℝ) :
    sample (mulConv (kappa G) F H) ρ t = sample H ρ t * sample F ρ t := by
  have hi : Integrable (mulConv (kappa G) F H) (kappa G) :=
    ((measurePreserving_prod_inv_mul (kappa G) (kappa G)).integrable_comp_of_integrable
      (hF.mul_prod hH)).integral_prod_right
  rw [sample_eq_fourier hi, sample_eq_fourier hF, sample_eq_fourier hH]
  exact URep.fourier_mulConv _ hF hH

lemma sample_measConv (μ : Measure (TimeGroup G)) [IsFiniteMeasure μ]
    (hF : Integrable F (kappa G)) (ρ : UDual G) (t : ℝ) :
    sample (measConv μ F) ρ t = sample F ρ t * (TimeMode.urep (ρ, t)).fourier μ 1 := by
  have hi : Integrable (measConv μ F) (kappa G) :=
    ((measurePreserving_prod_inv_mul μ (kappa G)).integrable_comp_of_integrable
      (hF.comp_snd μ)).integral_prod_right
  rw [sample_eq_fourier hi, sample_eq_fourier hF]
  exact URep.fourier_measConv _ μ hF

lemma sample_mulConv_real {f g : TimeGroup G → ℝ} (hf : Integrable f (kappa G))
    (hg : Integrable g (kappa G)) (ρ : UDual G) (t : ℝ) :
    sample (fun z => ((mulConv (kappa G) f g z : ℝ) : ℂ)) ρ t =
      sample (fun z => (g z : ℂ)) ρ t * sample (fun z => (f z : ℂ)) ρ t := by
  have hf' : Integrable (fun z => (f z : ℂ)) (kappa G) := hf.ofReal
  have hg' : Integrable (fun z => (g z : ℂ)) (kappa G) := hg.ofReal
  rw [← sample_mulConv hf' hg']
  congr 1
  funext z
  simp only [mulConv, ← integral_complex_ofReal, Complex.ofReal_mul]

end OAI.NumberTheory.Langlands.ArithmeticIntersections
