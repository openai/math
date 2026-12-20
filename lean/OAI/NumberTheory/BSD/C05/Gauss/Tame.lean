module
public import OAI.NumberTheory.BSD.C05.Gauss.Slow
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Measures under which Slow functions are integrable
-/

public section
noncomputable section
set_option autoImplicit false
open ProbabilityTheory MeasureTheory
namespace OAI.NumberTheory.BSD

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [PseudoMetricSpace Y] [MeasurableSpace Y]

/-- Measure on a separable metric space with all moments finite.

Fields are not global instances; in generic proofs, use `letI := Tame.finite (μ := μ)`
etc., or even `obtain ⟨_, _, _, _⟩ := (inferInstance : Tame μ)`.
-/
class Tame (μ : Measure X) : Prop where
  borel : BorelSpace X
  second : SecondCountableTopology X
  finite : IsFiniteMeasure μ
  moments (x₀ : X) (n : ℕ) : Integrable (fun x => (2 + dist x x₀)^n) μ

namespace Tame

instance (priority := 90) gaussian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (μ : Measure E) [IsGaussian μ] : Tame μ := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun x₀ n => ?_⟩
  have hu : MemLp (fun x => 2 + dist x x₀) n μ := by
    simp only [dist_eq_norm]
    have hm := ((IsGaussian.memLp_id μ n (by simp)).sub (memLp_const x₀)).norm
    have ha := (memLp_const (2:ℝ)).add hm
    exact ha
  have e (x : E) : ‖2 + dist x x₀‖ = 2 + dist x x₀ := Real.norm_of_nonneg (by positivity)
  simpa only [e] using hu.integrable_norm_pow'

instance (priority := 80) compact [BorelSpace X] [CompactSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] : Tame μ :=
  ⟨inferInstance, inferInstance, inferInstance, fun _ _ =>
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)⟩

instance prod (μ : Measure X) (ν : Measure Y) [hμ : Tame μ] [hν : Tame ν] :
    Tame (μ.prod ν) := by
  obtain ⟨_, _, _, hμ⟩ := hμ
  obtain ⟨_, _, _, hν⟩ := hν
  refine ⟨inferInstance, inferInstance, inferInstance, fun z n => ?_⟩
  refine (((hμ z.1 n).comp_fst ν).add ((hν z.2 n).comp_snd μ)).mono' (by fun_prop)
    (Filter.Eventually.of_forall (fun w => ?_))
  rw [Real.norm_of_nonneg (by positivity), Prod.dist_eq, Pi.add_apply]
  cases le_total (dist w.1 z.1) (dist w.2 z.2) with
  | inl h => rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
  | inr h => rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)

theorem mono {μ ν : Measure X} [h : Tame μ] (hν : ν ≤ μ) : Tame ν := by
  obtain ⟨b, s, _, m⟩ := h
  exact ⟨b, s, isFiniteMeasure_of_le _ hν, fun x n => (m x n).mono_measure hν⟩

instance restrict (μ : Measure X) [Tame μ] (s : Set X) : Tame (μ.restrict s) :=
  mono Measure.restrict_le_self

end Tame

namespace Slow

variable {E : Type*} [NormedAddCommGroup E] {μ : Measure X} [Tame μ] {f : X → E}

theorem integrable (hf : Slow f) : Integrable f μ := by
  let := Tame.borel μ
  let := Tame.second μ
  cases isEmpty_or_nonempty X
  · rw [show f = fun _ => 0 from funext (fun x => isEmptyElim x)]
    exact integrable_zero ..
  · let x := Classical.ofNonempty (α := X)
    obtain ⟨n, h⟩ := hf.bd_norm x
    exact (Tame.moments x n).mono' hf.stronglyMeasurable.aestronglyMeasurable
      (Filter.Eventually.of_forall h)

theorem memLp (hf : Slow f) {p : ENNReal} (hp : p ≠ ⊤) : MemLp f p μ := by
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hp
  let := Tame.finite (μ := μ)
  refine MemLp.mono_exponent ?_ hn.le
  rw [← integrable_norm_rpow_iff hf.integrable.aestronglyMeasurable ((bot_le.trans_lt hn).ne')
    (by simp), ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast]
  exact (hf.norm.pow n).integrable

end Slow
end OAI.NumberTheory.BSD
