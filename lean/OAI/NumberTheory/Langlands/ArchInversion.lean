module

public import OAI.NumberTheory.Langlands.Oscillation
public import OAI.NumberTheory.Langlands.ArchBasic
import OAI.NumberTheory.Langlands.ArchAlt
import OAI.NumberTheory.Langlands.ArchMeasure
import OAI.NumberTheory.Langlands.ExplicitDigamma

/-!
# Inversion of archimedean term
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Set Filter
open scoped Real ComplexConjugate Topology

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands


lemma archKernel_polar (a : ℂ) (x : ℝ) :
    archKernel a x = archDensity a.re x * exp (-I*a.im*x) := by
  simp only [archKernel, archDensity]
  push_cast
  rw [div_mul_eq_mul_div, ← exp_add, show -↑a.re*x + -I*a.im*x = -a*x by
    linear_combination -(x:ℂ) * re_add_im a]

lemma digammaℝ_vertical {a : ℂ} (ha : 0 < a.re) (t : ℝ) :
    digammaℝ a - digammaℝ (a+I*t) =
      ∫ x : ℝ, (exp (-I*t*x) - 1) * exp (-I*a.im*x) ∂archMeasure a.re := by
  rw [integral_archMeasure, digammaℝ_sub_eq_integral_archKernel ha (by simpa using ha)]
  congr 1
  funext x
  rw [← archKernel_mul_exp, archKernel_polar, real_smul, neg_mul]
  ring_nf

lemma Inverts.arch {f g : ℝ → ℂ} (h : Inverts f g) {μ : ℂ}
    (ha : 0 < (1/2+μ).re) (hi : ArchIntegrable μ f) :
    HasIntegralValue volume
      (fun t : ℝ ↦ -digammaℝ (1/2+μ+I*t) * g t)
      (2*π * archDist μ f) := by
  have hm : HasLogOsc (archMeasure (1/2+μ).re) :=
    ⟨archMeasure_ae_pos _, integrable_arch_id ha, integral_arch_min_bound ha⟩
  have ho := h.osc hm measurable_id' (fun _ ↦ rfl)
    (k := fun x ↦ exp (-I*(1/2+μ).im*x)) (by fun_prop)
    (by intro x; simp [norm_exp])
  refine ((h.zero.const_mul (-digammaℝ (1/2+μ))).add ho).congr (fun t ↦ ?_) ?_
  · rw [← digammaℝ_vertical ha]
    ring
  rw [archDist_eq ha hi, integral_archMeasure, mul_add]
  congr 1
  · ring
  congr 2
  funext x
  rw [real_smul, archKernel_polar]
  ring

end OAI.NumberTheory.Langlands
