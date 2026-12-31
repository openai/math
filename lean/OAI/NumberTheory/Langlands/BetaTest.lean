module

public import OAI.NumberTheory.Langlands.Beta
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Integrability of tests vanishing at zero
-/

@[expose] public section

open MeasureTheory Filter
open scoped ContDiff

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {a : ℝ}


lemma integrable_archMeasure_of_le (ha : 0 < a)
    (hf : AEStronglyMeasurable f (archMeasure a))
    (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C * |x|) :
    Integrable f (archMeasure a) := by
  obtain ⟨C, hC⟩ := hb
  exact ((integrable_arch_id ha).abs.const_mul C).mono' hf (Eventually.of_forall hC)

lemma integrable_betaMeasure_of_le (S : Set Nat.Primes)
    (hf : Continuous f) (hc : HasCompactSupport f)
    (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C * |x|) :
    Integrable f (betaMeasure S) :=
  (integrable_archMeasure_of_le (by positivity) hf.aestronglyMeasurable hb).add_measure
    (hf.integrable_of_hasCompactSupport hc)

lemma integrable_betaMeasure_of_test [NormedSpace ℝ E] (S : Set Nat.Primes)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hz : f 0 = 0) :
    Integrable f (betaMeasure S) := by
  obtain ⟨C, h⟩ := hf.lipschitzWith_of_hasCompactSupport hc (by simp)
  exact integrable_betaMeasure_of_le S hf.continuous hc ⟨C,
    fun x ↦ by simpa [hz] using h.dist_le_mul x 0⟩

end OAI.NumberTheory.Langlands
