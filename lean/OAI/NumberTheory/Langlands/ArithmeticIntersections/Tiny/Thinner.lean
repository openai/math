module

public import OAI.NumberTheory.Langlands.LMS.Average

/-! # Restriction to a smaller probability space -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
open MeasureTheory Filter LMS
open scoped Topology

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Properties of an extension map at the level of real random variables.
Allows incomparable σ-algebras (e.g. one on a smaller field but completed). -/
structure Thinner (μ : Measure Ω) (ν : Measure Ω') (forget : Ω' → Ω) : Prop where
  tendsto : Tendsto forget (ae ν) (ae μ)
  meas {f : Ω → ℝ} (hf : AEMeasurable f μ) : AEMeasurable (f ∘ forget) ν
  avg {f : Ω → ℝ} (hf : AEMeasurable f μ) (a) :
    Average μ a f ↔ Average ν a (f ∘ forget)

namespace Thinner

variable {μ : Measure Ω} {ν : Measure Ω'} {forget : Ω' → Ω}
  (h : Thinner μ ν forget)

include h

lemma trans {Ω'' : Type} [MeasurableSpace Ω''] {κ : Measure Ω''}
    {forget' : Ω'' → Ω'} (h' : Thinner ν κ forget') :
    Thinner μ κ (forget ∘ forget') where
  tendsto := h.tendsto.comp h'.tendsto
  meas hf := h'.meas (h.meas hf)
  avg hf a := (h.avg hf a).trans (h'.avg (h.meas hf) a)

lemma extend {f : Ω → ℝ} {a} (hf : Average μ a f) :
    Average ν a (f ∘ forget) :=
  (h.avg hf.integrable.aestronglyMeasurable.aemeasurable a).mp hf

lemma restrict {f : Ω → ℝ} (hf : AEMeasurable f μ) (hint : Integrable (f ∘ forget) ν) :
    Integrable f μ :=
  ((h.avg hf _).mpr ⟨hint, rfl⟩).integrable

end Thinner

lemma thinner_trim {α : Type} {m m0 : MeasurableSpace α} (hm : m ≤ m0) (μ : @Measure α m0) :
    @Thinner α α m m0 (μ.trim hm) μ id := by
  refine @Thinner.mk α α m m0 _ _ _ ?_ ?_ ?_
  · exact fun _ h => ae_of_ae_trim hm (P := (· ∈ _)) h
  · exact fun {_} hf => aemeasurable_of_aemeasurable_trim hm hf
  · intro f hf a
    rw [Function.comp_id]
    have e := integral_trim_ae hm hf.aestronglyMeasurable
    constructor
    · rintro ⟨hf, ha⟩
      exact ⟨integrable_of_integrable_trim hm hf, e.trans ha⟩
    · rintro ⟨⟨-,hf'⟩,ha⟩
      let := m
      refine ⟨⟨hf.aestronglyMeasurable,?_⟩,e.symm.trans ha⟩
      simpa only [HasFiniteIntegral, lintegral_trim_ae hm hf.enorm] using hf'

lemma thinner_completion (μ : Measure Ω) :
    Thinner μ μ.completion (fun x => x) := by
  have hm : (inferInstance : MeasurableSpace Ω) ≤
      (inferInstance : MeasurableSpace (NullMeasurableSpace Ω μ)) :=
    fun _ h => h.nullMeasurableSet
  have e : Measure.trim (α := Ω) μ.completion hm = μ := Measure.ext fun _ h =>
    (trim_measurableSet_eq hm h).trans rfl
  have h := thinner_trim hm μ.completion
  rw [e] at h
  exact h

lemma completion_thinner (μ : Measure Ω) :
    Thinner μ.completion μ (fun x => x) := by
  let fgt : Ω → NullMeasurableSpace Ω μ := fun x => x
  have h {f : NullMeasurableSpace Ω μ → ℝ} (hf : AEMeasurable f μ.completion) :
      AEMeasurable (f ∘ fgt) μ := by
    obtain ⟨g,hg,hfg⟩ := hf
    exact (NullMeasurable.aemeasurable (μ := μ) (f := g ∘ fgt) hg).congr hfg.symm
  refine ⟨?_, h, fun {_} hf a => ?_⟩
  · exact fun _ h => h
  exact ((thinner_completion μ).avg (h hf) a).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny
