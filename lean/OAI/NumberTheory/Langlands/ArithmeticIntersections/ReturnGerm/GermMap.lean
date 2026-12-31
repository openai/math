module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelGerm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSparse

/-!
# Transporting a germ across a map of evaluations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

variable {α : Type*} [HasPrimeEvals α]

namespace ReturnGerm

open MeasureTheory.Langlands

variable {β : Type*} [HasPrimeEvals β]

/-- Carry a germ along a probability-preserving map of evaluation spaces.
The measure condition need only hold at primes used by the germ. -/
theorem map_eval {P : α} (γ : ReturnGerm P) (Q : β)
    (f : ∀ p, PEval P p → PEval Q p)
    (h : ∀ᶠ i in γ.filter, MeasurePreserving (f i.2.1) (pLaw P i.2.1) (pLaw Q i.2.1)) :
    ∃ γ' : ReturnGerm Q,
      γ'.filter = γ.filter.map (fun i => (i.1, ⟨i.2.1, f i.2.1 i.2.2⟩)) := by
  let m (i : PIndex P) : PIndex Q := (i.1, ⟨i.2.1, f i.2.1 i.2.2⟩)
  let u := γ.ultra.map m
  have atTop' : Tendsto Prod.fst u.toFilter atTop :=
    tendsto_map'_iff.mpr γ.tendsto_atTop
  have ht : Tendsto pTime u.toFilter (𝓝 γ.time) :=
    tendsto_map'_iff.mpr γ.tendsto_time
  refine ⟨⟨u,atTop',_,ht,?_⟩, rfl⟩
  intro S hS
  change ∀ᶠ i in γ.filter, m i ∈ S
  let goodP p := MeasurePreserving (f p) (pLaw P p) (pLaw Q p)
  suffices ∀ᶠ i in inMeasureFilter γ.base (fun _ => pBeta P),
      goodP i.2.1 → m i ∈ S from h.mp (this.filter_mono γ.good)
  have hn : Tendsto (fun n => pBeta Q {q | (n,q) ∉ S}) γ.base.toFilter (𝓝 0) := hS
  rw [inMeasureFilter.eventually_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hn
    (fun _ => zero_le) (fun n => ?_)
  rw [pBeta_apply, pBeta_apply]
  refine ENNReal.tsum_le_tsum fun p => mul_le_mul_right ?_ _
  change pLaw P p {x | ¬ (goodP p → m (n,⟨p,x⟩) ∈ S)} ≤ _
  by_cases hp : goodP p
  · refine (measure_mono ?_).trans (hp.measure_preimage_le _)
    exact fun _ hx he => hx (fun _ => he)
  · simp [hp]

end ReturnGerm
end OAI.NumberTheory.Langlands.ArithmeticIntersections
