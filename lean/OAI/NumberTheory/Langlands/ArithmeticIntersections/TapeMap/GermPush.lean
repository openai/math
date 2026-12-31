module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelGerm

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.SampleMeasure

/-!
# Return germs under coordinatewise measure preserving maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open MeasureTheory.Langlands

open _root_.MeasureTheory Filter
open scoped ENNReal Topology

variable {α β : Type*} [HasPrimeEvals α] [HasPrimeEvals β]
variable {P : α} {Q : β}

abbrev EvalMap (P : α) (Q : β) :=
  ∀ p, PEval P p → PEval Q p

variable (f : EvalMap P Q)

def pointMap (x : PPoint P) : PPoint Q := ⟨x.1, f x.1 x.2⟩

def indexMap (x : PIndex P) : PIndex Q := (x.1, pointMap f x.2)

variable {D : Set Nat.Primes}
variable (hf : ∀ p ∈ D, MeasurePreserving (f p) (pLaw P p) (pLaw Q p))

private def masked (D : Set Nat.Primes) (s : Set (PPoint Q)) : Set (PPoint P) :=
  {x | x.1 ∈ D ∧ pointMap f x ∈ s}

private theorem mask_in {p} (hp : p ∈ D) (s) :
    Sigma.mk p ⁻¹' masked f D s = f p ⁻¹' (Sigma.mk p ⁻¹' s) :=
  Set.ext fun _ => and_iff_right hp

private theorem mask_out {p} (hp : p ∉ D) (s) :
    Sigma.mk p ⁻¹' masked f D s = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ h => hp h.1

include hf

private theorem meas_masked {s} (hs : MeasurableSet s) :
    MeasurableSet (masked f D s) := by
  rw [measurableSet_sigma]
  intro p
  by_cases hp : p ∈ D
  · rw [mask_in f hp]
    exact (measurableSet_sigma.mp hs p).preimage (hf p hp).measurable
  · rw [mask_out f hp]
    exact .empty

private theorem beta_masked {s} (hs : MeasurableSet s) :
    pBeta P (masked f D s) ≤ pBeta Q s := by
  have h := meas_masked f hf hs
  rw [pBeta, pBeta, Measure.sum_apply _ h, Measure.sum_apply _ hs]
  refine ENNReal.tsum_le_tsum fun p => ?_
  rw [Measure.smul_apply, Measure.smul_apply, Measure.map_apply (measurable_sigmaMk _) h,
    Measure.map_apply (measurable_sigmaMk _) hs]
  by_cases hp : p ∈ D
  · rw [mask_in f hp,
      (hf p hp).measure_preimage (measurableSet_sigma.mp hs p).nullMeasurableSet]
  · rw [mask_out f hp, measure_empty, smul_zero]
    exact zero_le

/-- Push a selected germ when point laws are transported at all relevant primes. -/
theorem exists_germ_map (γ : ReturnGerm P) (h : ∀ᶠ i in γ.filter, i.2.1 ∈ D) :
    ∃ δ : ReturnGerm Q, δ.time = γ.time ∧ δ.filter = map (indexMap f) γ.filter := by
  let u := γ.ultra.map (indexMap f)
  have hb : (u.map Prod.fst).toFilter = (γ.ultra.map Prod.fst).toFilter :=
    show map Prod.fst (map (indexMap f) γ.filter) = map (Prod.fst ∘ indexMap f) γ.filter from
      map_map
  refine ⟨
    { ultra := u
      tendsto_atTop := tendsto_map'_iff.mpr γ.tendsto_atTop
      time := γ.time
      tendsto_time := tendsto_map'_iff.mpr γ.tendsto_time
      good := ?_ }, rfl, rfl⟩
  rw [hb, inMeasureFilter.le_iff]
  intro s hs ht
  have hz := (inMeasureFilter.le_iff _).mp γ.good
    (fun x => masked f D (s x))
    (fun x => meas_masked f hf (hs x))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le) (fun x => beta_masked f hf (hs x)))
  exact eventually_map.mpr ((h.and hz).mono fun i hi hx => hi.2 ⟨hi.1, hx⟩)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap
