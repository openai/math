module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic

@[expose] public section
open Set Filter

namespace OAI.NumberTheory.Langlands.Antitone
open _root_.Antitone
open Langlands

variable {ι X : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  [TopologicalSpace X] [CompactSpace X]

/-- Decreasing closed sets in a compact space eventually lie in any open
neighborhood of their intersection. -/
lemma eventually_subset_of_iInter_subset {s : ι → Set X} (hs : Antitone s)
    (hc : ∀ i, IsClosed (s i)) {U : Set X} (hU : IsOpen U) (h : (⋂ i, s i) ⊆ U) :
    ∀ᶠ i in atTop, s i ⊆ U := by
  have H : Disjoint Uᶜ (⋂ i, s i) :=
    Set.disjoint_left.mpr (fun _ hx hy => hx (h hy))
  obtain ⟨i, hi⟩ := hU.isClosed_compl.isCompact.elim_directed_family_closed
    s hc H hs.directed_ge
  filter_upwards [eventually_ge_atTop i] with j hj x hx
  by_contra hn
  exact Set.disjoint_left.mp hi hn (hs hj hx)

@[to_additive]
lemma eventually_subset_of_iInf_subgroup_eq_bot [Group X] {s : ι → Subgroup X}
    (hs : Antitone s) (hc : ∀ i, IsClosed (s i : Set X))
    (h : ⨅ i, s i = ⊥) {U : Set X} (hU : U ∈ nhds 1) :
    ∀ᶠ i in atTop, (s i : Set X) ⊆ U := by
  obtain ⟨V, hVU, ho, hV⟩ := mem_nhds_iff.mp hU
  have ha : Antitone (fun i => (s i : Set X)) := fun _ _ hij => hs hij
  refine (ha.eventually_subset_of_iInter_subset hc ho ?_).mono fun _ hi => hi.trans hVU
  rw [← Subgroup.coe_iInf, h, Subgroup.coe_bot, singleton_subset_iff]
  exact hV

end OAI.NumberTheory.Langlands.Antitone
