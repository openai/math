module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelGerm

/-!
# Limits and events at germs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

variable {α : Type*} [HasPrimeEvals α] {P : α}
variable {X : Type*} [TopologicalSpace X]
variable {G : Type*}

namespace ReturnGerm

open MeasureTheory.Langlands

variable (γ : ReturnGerm P)

theorem tendsto_base : Tendsto Prod.fst γ.filter γ.base.toFilter := le_rfl
theorem base_le : γ.base.toFilter ≤ atTop := γ.tendsto_atTop

theorem tendsto_logPrime :
    Tendsto (fun i => logPrime i.2.1) γ.filter atTop := by
  simpa only [pTime, sub_add_cancel] using γ.tendsto_time.add_atTop γ.tendsto_atTop

theorem tendsto_prime :
    Tendsto (fun i => i.2.1) γ.filter cofinite := by
  intro U hU
  change ∀ᶠ i in γ.filter, i.2.1 ∈ U
  obtain ⟨b,hb⟩ := ((mem_cofinite.mp hU).image logPrime).bddAbove
  filter_upwards [γ.tendsto_logPrime.eventually (eventually_gt_atTop b)] with i hi
  by_contra hn
  exact (hb (Set.mem_image_of_mem logPrime (show i.2.1 ∈ Uᶜ from hn))).not_gt hi

theorem tendsto_lim_of_compact [Nonempty X] {K : Set X} (hk : IsCompact K)
    {f : PIndex P → X} (h : ∀ᶠ i in γ.filter, f i ∈ K) :
    Tendsto f γ.filter (𝓝 (γ.lim f)) := by
  obtain ⟨x, _, hx⟩ := hk.ultrafilter_le_nhds (γ.ultra.map f) (le_principal_iff.mpr h)
  exact tendsto_nhds_limUnder ⟨x,hx⟩

theorem tendsto_lim [Nonempty X] [CompactSpace X] (f : PIndex P → X) :
    Tendsto f γ.filter (𝓝 (γ.lim f)) :=
  γ.tendsto_lim_of_compact isCompact_univ (.of_forall fun _ => Set.mem_univ _)

theorem tendsto_theta [TopologicalSpace G] [CompactSpace G] [Nonempty G]
    (s : Sample P G) : Tendsto s.theta γ.filter (𝓝 (γ.theta s)) :=
  (continuous_ofAdd.tendsto _ |>.comp γ.tendsto_time).prodMk_nhds (γ.tendsto_lim _)

theorem filter_le :
    γ.filter ≤ inMeasureFilter atTop (fun _ => pBeta P) :=
  γ.good.trans (inMeasureFilter.mono γ.base_le)

theorem eventually_of_measure {p : PIndex P → Prop}
    (h : Tendsto (fun n => pBeta P {q | ¬ p (n,q)}) atTop (𝓝 0)) :
    ∀ᶠ i in γ.filter, p i :=
  γ.filter_le (inMeasureFilter.eventually_iff.mpr h)

theorem Selected.eventually_uses {γ : ReturnGerm P} {s : Sample P G}
    (h : γ.Selected s) :
    ∀ᶠ i in γ.filter, i.2.1 ∈ s.uses :=
  (show ∀ᶠ i in γ.filter, i.2 ∈ s.event from h).mono fun i hi => ⟨i.2.2,hi⟩

/-- If an event lies in a compact time window and is avoided at all
germs, then it is negligible. Use on fixed-margin exceptions. -/
theorem negligible {l : Filter ℝ} (hl : l ≤ atTop)
    (p : PIndex P → Prop) {K : Set ℝ} (hk : IsCompact K)
    (hw : ∀ i, p i → pTime i ∈ K)
    (h : ∀ γ : ReturnGerm P, γ.base.toFilter ≤ l → γ.time ∈ K →
      (∀ᶠ i in γ.filter, p i) → False) :
    Tendsto (fun n => pBeta P {q | p (n,q)}) l (𝓝 0) := by
  have h' : ∀ᶠ i in inMeasureFilter l (fun _ => pBeta P), ¬ p i := by
    apply inMeasureFilter.eventually_ultra
    intro v hv hv'
    rw [Ultrafilter.eventually_not]
    intro hp
    obtain ⟨t,ht,ht'⟩ := hk.ultrafilter_le_nhds (v.map pTime)
      (le_principal_iff.mpr (hp.mono hw))
    exact h ⟨v, hv.mono_right hl, t, ht', hv'⟩ hv ht hp
  simpa only [inMeasureFilter.eventually_iff, not_not] using h'

end ReturnGerm

end OAI.NumberTheory.Langlands.ArithmeticIntersections
