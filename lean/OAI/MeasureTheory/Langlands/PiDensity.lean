module

public import Mathlib.Probability.Independence.Integration

/-! ## Finite product probability: marginals and product density -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace OAI.MeasureTheory.Langlands.PiDensity

variable {ι : Type*} [Fintype ι] {Ω : ι → Type*}
  [∀ i, MeasurableSpace (Ω i)]
  (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

lemma marginal {κ : Type*} [Fintype κ] {j : κ → ι} (hj : Function.Injective j) :
    MeasurePreserving (fun x k => x (j k)) (Measure.pi μ) (Measure.pi fun k => μ (j k)) := by
  refine ⟨by fun_prop, ?_⟩
  have h : iIndepFun (fun i => Function.eval i) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  refine ((h.precomp hj).map_fun_eq_pi_map (fun k => (measurable_pi_apply _).aemeasurable)).trans ?_
  exact congrArg Measure.pi (funext fun k => (measurePreserving_eval μ (j k)).map_eq)

lemma lintegral_prod {f : ∀ i, Ω i → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, f i y ∂μ i :=
  (lintegral_prod_eq_prod_lintegral_of_indepFun _ _
    (iIndepFun_pi fun i => (hf i).aemeasurable)
    (fun i => (hf i).comp (measurable_pi_apply _))).trans <|
  Finset.prod_congr rfl fun i _ => (measurePreserving_eval μ i).lintegral_comp (hf i)

lemma withDensity_prod {f : ∀ i, Ω i → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    {ν : ∀ i, Measure (Ω i)} [∀ i, SigmaFinite (ν i)]
    (h : ∀ i, (μ i).withDensity (f i) = ν i) :
    (Measure.pi μ).withDensity (fun x => ∏ i, f i (x i)) = Measure.pi ν := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hm : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hm, ← lintegral_indicator hm]
  refine Eq.trans ?_ ((lintegral_prod μ (fun i => (hf i).indicator (hs i))).trans ?_)
  · congr 1
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i,hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [lintegral_indicator (hs i), ← h i, withDensity_apply _ (hs i)]

end OAI.MeasureTheory.Langlands.PiDensity
