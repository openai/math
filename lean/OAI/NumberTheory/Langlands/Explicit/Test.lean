module

public import OAI.Analysis.Langlands.FourierDefs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import OAI.Analysis.Langlands.LaplaceVerticalStrips
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Test functions for recurrence
-/

@[expose] public section
noncomputable section

open Complex Filter Set
open scoped ContDiff ComplexConjugate Topology

namespace OAI.NumberTheory.Langlands.Explicit

open Analysis.Langlands

structure Test (f : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f

def slide (f : ℝ → ℂ) (y x : ℝ) : ℂ := f (x-y)
def mirror (f : ℝ → ℂ) (x : ℝ) : ℂ := conj (f (-x))

section

variable (f : ℝ → ℂ) (y : ℝ)

@[simp] lemma slide_zero : slide f 0 = f := by ext; simp [slide]

lemma mirror_slide : mirror (slide f y) = slide (mirror f) (-y) := by
  ext; simp [slide,mirror]; ring_nf

lemma laplace_slide (z : ℂ) :
    laplace (slide f y) z = exp (z*y) * laplace f z := laplace_comp_sub_right ..

lemma laplace_mirror (z : ℂ) :
    laplace (mirror f) z = conj (laplace f (-conj z)) := by
  unfold mirror
  rw [laplace_conj,laplace_comp_neg]

end

namespace Test

variable {f : ℝ → ℂ} (hf : Test f)
include hf

lemma continuous : Continuous f := hf.smooth.continuous

lemma bounded : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C :=
  hf.continuous.bounded_above_of_compact_support hf.compact

lemma slide (y : ℝ) : Test (slide f y) :=
  ⟨hf.smooth.comp (by fun_prop), hf.compact.comp_homeomorph (Homeomorph.subRight y)⟩

lemma mirror : Test (mirror f) :=
  ⟨conjCLE.contDiff.comp (hf.smooth.comp (by fun_prop)),
    (hf.compact.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero _)⟩

lemma analyticAt_laplace (z : ℂ) : AnalyticAt ℂ (laplace f) z :=
  Analysis.Langlands.analyticAt_laplace (.of_forall (laplaceIntegrable_of_compact hf.continuous hf.compact))

lemma radius : ∃ r : ℝ, 0 < r ∧ ∀ y, tsupport (Explicit.slide f y) ⊆ Metric.closedBall y r := by
  obtain ⟨a,ha⟩ := hf.compact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max a 1, by positivity, fun y ↦ closure_minimal ?_ Metric.isClosed_closedBall⟩
  intro x hx
  have hm : x-y ∈ Metric.closedBall 0 a := ha (subset_tsupport f hx)
  simp [Metric.mem_closedBall] at hm
  exact Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hm.trans (le_max_left _ _))

lemma eventually_slide (a : ℝ) : ∀ᶠ y in atTop, tsupport (Explicit.slide f y) ⊆ Ici a := by
  obtain ⟨r,-,hr⟩ := hf.radius
  filter_upwards [eventually_ge_atTop (a+r)] with y hy x hx
  have := Metric.mem_closedBall.mp (hr y hx)
  rw [Real.dist_eq, abs_le] at this
  exact mem_Ici.mpr (by linarith)

end Test
end OAI.NumberTheory.Langlands.Explicit
