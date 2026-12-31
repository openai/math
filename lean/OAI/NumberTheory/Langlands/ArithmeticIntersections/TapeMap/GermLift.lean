module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.GermPush
public import Mathlib.MeasureTheory.Measure.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSparse

/-!
# Lifting germs through regular measure-preserving maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap

open MeasureTheory.Langlands

open Filter _root_.MeasureTheory
open scoped ENNReal Topology

/-- Arbitrary sets. -/
theorem law_le_preimage {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} [μ.OuterRegular] {ν : Measure Y} {f : X → Y}
    (hc : IsClosedMap f) (hf : MeasurePreserving f μ ν) (s : Set Y) :
    ν s ≤ μ (f ⁻¹' s) := by
  by_contra! h
  obtain ⟨t,hs,ht,h⟩ := (f ⁻¹' s).exists_isOpen_lt_of_lt _ h
  let u := (f '' tᶜ)ᶜ
  have ho : IsOpen u := (hc _ ht.isClosed_compl).isOpen_compl
  have le : ν s ≤ ν u := by
    apply measure_mono
    rintro y hy ⟨x,hx,rfl⟩
    exact hx (hs hy)
  rw [← hf.measure_preimage ho.measurableSet.nullMeasurableSet] at le
  apply h.not_ge
  refine le.trans (measure_mono fun x hx => ?_)
  by_contra h'
  exact hx ⟨x,h',rfl⟩

private theorem lift_ultra {X Y : Type*} (f : X → Y) (l : Filter X)
    (v : Ultrafilter Y) (hv : v.toFilter ≤ map f l) :
    ∃ u : Ultrafilter X, u.toFilter ≤ l ∧ u.map f = v := by
  have : (l ⊓ comap f v.toFilter).NeBot := by
    rw [← map_neBot_iff f, Filter.push_pull, inf_of_le_right hv]
    infer_instance
  exact ⟨.of _, (Ultrafilter.of_le _).trans inf_le_left,
    Ultrafilter.eq_of_le (map_le_iff_le_comap.mpr
      ((Ultrafilter.of_le _).trans inf_le_right))⟩

variable {α β : Type*} [HasPrimeEvals α] [HasPrimeEvals β]
variable {P : α} {Q : β}

variable (f : EvalMap P Q) {D : Set Nat.Primes}
variable (hf : ∀ p ∈ D, ∀ s, pLaw Q p s ≤ pLaw P p (f p ⁻¹' s))
include hf

private theorem beta_preimage (s : Set (PPoint Q)) :
    pBeta Q {i | i.1 ∈ D ∧ i ∈ s} ≤ pBeta P (pointMap f ⁻¹' s) := by
  rw [pBeta_apply, pBeta_apply]
  apply ENNReal.tsum_le_tsum
  intro p
  apply mul_le_mul_right
  by_cases hp : p ∈ D
  · refine le_trans ?_ (hf p hp (Sigma.mk p ⁻¹' s))
    exact measure_mono fun _ hx => hx.2
  · have e : Sigma.mk p ⁻¹' {i : PPoint Q | i.1 ∈ D ∧ i ∈ s} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ h => hp h.1
    rw [e, measure_empty]
    exact zero_le

private theorem germ_le_map (γ : ReturnGerm Q) (h : ∀ᶠ i in γ.filter, i.2.1 ∈ D) :
    γ.filter ≤ map (indexMap f) (inMeasureFilter γ.base.toFilter fun _ => pBeta P) := by
  intro s hs
  have k := (inMeasureFilter.eventually_iff (p := fun i : PIndex P => indexMap f i ∈ s)).mp hs
  have hg : ∀ᶠ i in γ.filter, ¬ (i.2.1 ∈ D ∧ i ∉ s) := by
    apply γ.good
    apply (inMeasureFilter.eventually_iff (p := fun i => ¬ _)).mpr
    simp only [not_not]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds k (fun _ => zero_le)
      (fun n => beta_preimage f hf {x | (n,x) ∉ s})
  exact (hg.and h).mono fun _ ⟨hi,him⟩ => not_not.mp fun hn => hi ⟨him,hn⟩

/-- Lift any germ supported on `D` when preimages preserve outer measures there. -/
theorem exists_germ_lift (γ : ReturnGerm Q) (h : ∀ᶠ i in γ.filter, i.2.1 ∈ D) :
    ∃ δ : ReturnGerm P, γ.time = δ.time ∧ γ.filter = map (indexMap f) δ.filter := by
  obtain ⟨u, hu, he⟩ := lift_ultra (indexMap f)
    (inMeasureFilter γ.base.toFilter fun _ => pBeta P) γ.ultra (germ_le_map f hf γ h)
  have he' : map (indexMap f) u.toFilter = γ.filter := congrArg (·.toFilter) he
  have k : Tendsto (indexMap f) u.toFilter γ.filter := he'.le
  have hb : γ.base = u.map Prod.fst := by
    unfold ReturnGerm.base
    rw [← he, Ultrafilter.map_map]
    rfl
  rw [hb] at hu
  have et : pTime ∘ indexMap f = pTime := by
    funext i
    simp only [Function.comp_apply, pTime, indexMap, pointMap]
  have tt := γ.tendsto_time.comp k
  rw [et] at tt
  exact ⟨
    { ultra := u
      tendsto_atTop := γ.tendsto_atTop.comp k
      time := γ.time
      tendsto_time := tt
      good := hu }, rfl, he'.symm⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap
