module

public import OAI.MeasureTheory.Langlands.ReverseFatou
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Reverse Fatou with local control

Local eventual bounds let us reduce to the countably generated case.
-/

public section

open Filter MeasureTheory Set Topology TopologicalSpace

namespace OAI.MeasureTheory.Langlands

open NumberTheory.Langlands

theorem limsup_eIntegral_le_of_local {X I : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    {μ : Measure X} {l : Filter I} [l.NeBot] {F : I → X → EReal} {f : X → EReal}
    (hm : ∀ i, AEMeasurable (F i) μ) (hfm : AEMeasurable f μ)
    {g : X → ℝ} (hg : Integrable g μ)
    (hdom : ∀ᶠ i in l, ∀ x, F i x ≤ g x)
    (h : ∀ᵐ x ∂μ, ∀ r, f x < r → ∃ s ∈ 𝓝 x, ∀ᶠ i in l, ∀ y ∈ s, F i y ≤ r) :
    limsup (fun i => eIntegral μ (F i)) l ≤ eIntegral μ f := by
  classical
  by_contra! bad
  obtain ⟨r,hr,hr'⟩ := exists_between bad
  have freq : ∃ᶠ i in l, r ≤ eIntegral μ (F i) := by
    by_contra! hn
    exact hr'.not_ge (limsup_le_of_le (by isBoundedDefault) (hn.mono fun _ h => h.le))
  let B := countableBasis (X × EReal)
  let P (i : I) (s : B) := ∀ p ∈ s.val, F i p.1 ≤ p.2
  let Q (s : B) := ∀ᶠ i in l, P i s

  have ex (S : Finset B) : ∃ i, r ≤ eIntegral μ (F i) ∧ (∀ x, F i x ≤ g x) ∧
      ∀ s ∈ S, Q s → P i s := by
    have e : ∀ᶠ i in l, ∀ s ∈ S, Q s → P i s :=
      (eventually_all_finset S).mpr fun s _ => by
        by_cases hq : Q s
        · exact (show ∀ᶠ i in l, P i s from hq).mono fun _ h _ => h
        · exact .of_forall fun _ h => (hq h).elim
    exact (freq.and_eventually (hdom.and e)).exists
  choose i hi hi' hi'' using ex

  have lim : ∀ᵐ x ∂μ, limsup (fun S => F (i S) x) atTop ≤ min (f x) (g x) := by
    filter_upwards [h] with x hx
    refine le_min ?_ (limsup_le_of_le (by isBoundedDefault) (.of_forall fun S => hi' S x))
    apply le_of_forall_gt_imp_ge_of_dense
    intro a ha
    obtain ⟨b,hb,hba⟩ := exists_between ha
    obtain ⟨u,hu,he⟩ := hx b hb
    obtain ⟨s,hs,hsx,hsub⟩ := (isBasis_countableBasis _).mem_nhds_iff.mp
      (prod_mem_nhds hu (lt_mem_nhds hba))
    let s' : B := ⟨s,hs⟩
    have q : Q s' := he.mono fun _ h p hp =>
      (h p.1 (hsub hp).1).trans (le_of_lt (hsub hp).2)
    exact limsup_le_of_le (by isBoundedDefault) ((eventually_finset_mem_atTop s').mono
      fun S hS => hi'' S s' hS q (x,a) hsx)

  have le : limsup (fun S => eIntegral μ (F (i S))) atTop ≤
      eIntegral μ (fun x => min (f x) (g x)) :=
    limsup_eIntegral_le (fun S => hm (i S))
      (hfm.min (continuous_coe_real_ereal.measurable.comp_aemeasurable hg.aemeasurable))
      (fun _ => hg) hg (fun S => .of_forall (hi' S))
      (.of_forall fun _ => min_le_right ..) (.of_forall fun _ => tendsto_const_nhds)
      tendsto_const_nhds lim
  have ge : r ≤ limsup (fun S => eIntegral μ (F (i S))) atTop :=
    (le_liminf_of_le (by isBoundedDefault) (.of_forall hi)).trans (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault))
  exact hr.not_ge ((ge.trans le).trans (eIntegral_mono (fun _ => min_le_left ..)))

end OAI.MeasureTheory.Langlands
