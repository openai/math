module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Measures carried by countably many points; pure point part
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open MeasureTheory Set Filter
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def PurePoint (μ : Measure X) : Prop :=
  ∃ s : Set X, s.Countable ∧ ∀ᵐ x ∂μ, x ∈ s

def points (μ : Measure X) : Set X := {x | 0 < μ {x}}

def purePoint (μ : Measure X) : Measure X := μ.restrict (points μ)

variable [MeasurableSingletonClass X] {μ ν : Measure X}

lemma countable_points (μ : Measure X) [SFinite μ] : (points μ).Countable := by
  exact Measure.countable_meas_level_set_pos (μ := μ) measurable_id

omit [MeasurableSingletonClass X] in
lemma purePoint_le (μ : Measure X) : purePoint μ ≤ μ := Measure.restrict_le_self

lemma purePoint_pure (μ : Measure X) [SFinite μ] : PurePoint (purePoint μ) :=
  ⟨_, countable_points μ, ae_restrict_mem (countable_points μ).measurableSet⟩

@[simp]
lemma purePoint_singleton (μ : Measure X) (x : X) : purePoint μ {x} = μ {x} := by
  by_cases h : 0 < μ {x}
  · rw [purePoint, Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_left.mpr (singleton_subset_iff.mpr (show x ∈ points μ from h))]
  · exact (purePoint_le μ _).antisymm ((not_lt.mp h).trans bot_le)

lemma purePoint_split (μ : Measure X) [SFinite μ] :
    ∃ ν, purePoint μ + ν = μ ∧ NullSingletonClass ν := by
  let ν := μ.restrict (points μ)ᶜ
  refine ⟨ν, Measure.restrict_add_restrict_compl (countable_points μ).measurableSet, ⟨fun x => ?_⟩⟩
  by_cases h : 0 < μ {x}
  · have hx : x ∉ (points μ)ᶜ := not_not.mpr h
    rw [Measure.restrict_apply (measurableSet_singleton _),
      singleton_inter_of_notMem hx, measure_empty]
  · exact bot_unique ((Measure.restrict_le_self _).trans (not_lt.mp h))

namespace PurePoint

lemma sum_restrict (h : PurePoint μ) : Measure.sum (fun x : X => μ.restrict {x}) = μ := by
  obtain ⟨s,hs,hm⟩ := h
  have := hs.to_subtype
  have hu : (⋃ x : s, {(x:X)}) = s := by ext; simp
  calc
    _ = Measure.sum (fun x : s => μ.restrict {(x:X)}) := by
      ext t ht
      rw [Measure.sum_apply _ ht, Measure.sum_apply _ ht]
      symm
      apply tsum_subtype_eq_of_support_subset (f := fun i => μ.restrict {i} t)
      intro x hx
      by_contra he
      have hz : μ {x} = 0 := measure_mono_null (show {x} ⊆ {y|y ∉ s} from
        singleton_subset_iff.mpr he) hm
      exact hx (by simp [Measure.restrict_singleton, hz])
    _ = μ.restrict s := by
      rw [← Measure.restrict_iUnion _ (fun _ => measurableSet_singleton _), hu]
      exact fun _ _ h => disjoint_singleton.mpr (fun eq => h (Subtype.ext eq))
    _ = μ := Measure.restrict_eq_self_of_ae_mem hm

lemma ext (h : PurePoint μ) (k : PurePoint ν) (e : ∀ x, μ {x} = ν {x}) : μ = ν := by
  rw [← h.sum_restrict, ← k.sum_restrict]
  simp only [Measure.restrict_singleton, e]

lemma lintegral (h : PurePoint μ) (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ = ∑' x, μ {x} * f x := by
  nth_rw 1 [← h.sum_restrict]
  simp only [lintegral_sum_measure, lintegral_singleton]
  exact tsum_congr fun _ => mul_comm ..

lemma hasSum_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : PurePoint μ) {f : X → E} (hf : Integrable f μ) :
    HasSum (fun x => μ.real {x} • f x) (∫ x, f x ∂μ) := by
  rw [← h.sum_restrict] at hf
  simpa only [integral_singleton, h.sum_restrict] using hasSum_integral_measure hf

omit [MeasurableSingletonClass X] in
lemma map [MeasurableSingletonClass Y] (h : PurePoint μ) {f : X → Y} (hf : Measurable f) :
    PurePoint (μ.map f) := by
  obtain ⟨s,hs,hm⟩ := h
  refine ⟨_,hs.image f, ?_⟩
  apply (ae_map_iff hf.aemeasurable (hs.image f).measurableSet).mpr
  exact hm.mono fun _ hx => mem_image_of_mem _ hx

end PurePoint
end OAI.NumberTheory.Langlands.ArithmeticIntersections
