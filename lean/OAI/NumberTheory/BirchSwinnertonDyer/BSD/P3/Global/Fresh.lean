module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Series
public import Mathlib.Order.Filter.CountableInter

/-!
# Tail convention

To specify that something holds on a tail (cocountable set) of supports
covering s, we use the through-filter of s. It makes shrinking supports
implicit. Also define the fresh filter on blocks (avoid any prescribed
countable set).

For polarization we'll select an uncountable family of
disjoint blocks via `Frequently` on this filter,
even if the initial selection is among countably many cases.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open Filter

variable {I : Type} {s t : Set I}

/-- Supports through s: eventually P if some tail T has P on all
subsets of the union of T and s. -/
def through (s : Set I) : Filter (Set I) :=
  ofCountableInter {A | ∃ c : Set I, c.Countable ∧ ∀ u ⊆ s ∪ cᶜ, u ∈ A} (by
    intro S hS H
    have h (x : S) : ∃ c : Set I, c.Countable ∧ ∀ u ⊆ s ∪ cᶜ, u ∈ x.val := H x.property
    choose c hc h using h
    have : Countable S := hS
    refine ⟨⋃ x, c x, Set.countable_iUnion hc, fun u hu x hx => h ⟨x,hx⟩ u (hu.trans ?_)⟩
    exact Set.union_subset_union (by rfl) (Set.compl_subset_compl.mpr (Set.subset_iUnion _ _)))
    (by
      rintro _ _ ⟨c,hc,h⟩ H
      exact ⟨c,hc,fun u hu => H (h u hu)⟩)

instance : CountableInterFilter (through s) := by unfold through; infer_instance

theorem through_mono (hst : s ⊆ t) : through s ≤ through t := by
  rintro _ ⟨c,hc,h⟩
  exact ⟨c,hc,fun u hu => h u (hu.trans (Set.union_subset_union hst (by rfl)))⟩

variable {P : Set I → Prop}

theorem through_here (h : ∀ᶠ u in through s, P u) : P s := by
  obtain ⟨c,_,h⟩ := h
  exact h s Set.subset_union_left

theorem through_more (h : ∀ᶠ u in through (s ∪ t), P u) :
    ∀ᶠ v in through t, ∀ᶠ u in through (s ∪ v), P u := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,fun v hv => ⟨c,hc,fun u hu => h u (hu.trans ?_)⟩⟩
  refine Set.union_subset ?_ Set.subset_union_right
  rw [Set.union_assoc]
  exact Set.union_subset_union (by rfl) hv

theorem through_again (h : ∀ᶠ u in through s, P u) :
    ∀ᶠ v in through s, ∀ᶠ u in through v, P u := by
  simpa only [Set.empty_union] using
    (through_more (s := ∅) (t := s) (P := P) (by simpa))

theorem through_avoid (ht : t.Countable) (h : Disjoint t s) :
    ∀ᶠ u in through s, Disjoint t u :=
  ⟨t,ht,fun _ hu => (h.union_right disjoint_compl_right).mono_right hu⟩

/-- Fresh blocks filter. -/
def fresh (I : Type) : Filter (Block I) := comap Block.s (through ∅)

instance : CountableInterFilter (fresh I) := by unfold fresh; infer_instance

theorem fresh_iff {P : Block I → Prop} :
    (∀ᶠ b in fresh I, P b) ↔
      ∃ c : Set I, c.Countable ∧ ∀ b : Block I, Disjoint c b.s → P b := by
  rw [fresh, eventually_comap]
  change (∃ c : Set I, c.Countable ∧ ∀ u ⊆ ∅ ∪ cᶜ, ∀ b : Block I, b.s = u → P b) ↔ _
  simp only [Set.empty_union, Set.subset_compl_iff_disjoint_right]
  constructor
  · rintro ⟨c,h,H⟩
    exact ⟨c,h,fun b hb => H _ hb.symm b rfl⟩
  · rintro ⟨c,h,H⟩
    refine ⟨c,h,?_⟩
    rintro _ hb b rfl
    exact H b hb.symm

instance [Uncountable I] : (fresh I).NeBot := by
  apply Filter.neBot_iff.mpr
  rw [Ne, ← Filter.empty_mem_iff_bot]
  intro h
  obtain ⟨c,hc,h⟩ := (fresh_iff (P := fun _ => False)).mp h
  have hi : cᶜ.Infinite := by
    intro e
    exact Set.not_countable_univ (α := I) (by simpa using hc.union e.countable)
  obtain ⟨b,hb⟩ := Block.exists_subset hi
  exact h b (disjoint_compl_right.mono_right hb)

theorem fresh_avoid (h : s.Countable) : ∀ᶠ b in fresh I, Disjoint s b.s :=
  fresh_iff.mpr ⟨s,h,fun _ h => h⟩

theorem fresh_through (h : ∀ᶠ u in through s, P u) :
    ∀ᶠ b in fresh I, ∀ᶠ u in through (s ∪ b.s), P u :=
  (show Tendsto Block.s (fresh I) (through ∅) from tendsto_comap).eventually
    (p := fun v => ∀ᶠ u in through (s ∪ v), P u)
    (through_more (s := s) (t := ∅) (P := P) (by simpa))

theorem frequently_countable {α β : Type*} {L : Filter α} [CountableInterFilter L]
    [Countable β] {p : α → β → Prop}
    (h : ∃ᶠ a in L, ∃ b, p a b) : ∃ b, ∃ᶠ a in L, p a b := by
  contrapose! h
  simpa [not_frequently, eventually_countable_forall] using h

namespace Supports

variable {R : Type*} [Ring R] (σ : Supports I R)

/-- Tail scalar filter. -/
def scalars (s : Set I) : Filter R :=
  (through s).bind fun u => principal (σ.R u)

variable {σ} {p : R → Prop}

theorem scalars_iff :
    (∀ᶠ r in σ.scalars s, p r) ↔ ∀ᶠ u in through s, ∀ r ∈ σ.R u, p r :=
  Iff.rfl

theorem scalars_mono (h : s ⊆ t) : σ.scalars s ≤ σ.scalars t :=
  Filter.bind_mono (through_mono h) (Eventually.of_forall fun _ => le_rfl)

theorem scalars_here (h : ∀ᶠ r in σ.scalars s, p r) {r : R} (hr : r ∈ σ.R s) : p r :=
  through_here (scalars_iff.mp h) r hr

theorem fresh_scalars (h : ∀ᶠ r in σ.scalars s, p r) :
    ∀ᶠ b in fresh I, ∀ᶠ r in σ.scalars (s ∪ b.s), p r :=
  fresh_through (scalars_iff.mp h)

end Supports

lemma fresh_harvest {P : Block I → Prop} (h : ∃ᶠ b in fresh I, P b) :
    ∃ (J : Type) (b : J → Block I), Uncountable J ∧
      (∀ i, P (b i)) ∧ Pairwise fun i k => Disjoint (b i).s (b k).s := by
  let r (b c : Subtype P) := Disjoint b.val.s c.val.s
  let t := maxChain r
  have g : IsMaxChain r t := maxChain_spec
  refine ⟨t,fun b => b.val.val,?_,fun b => b.val.property, fun {b c} ne => ?_⟩
  · refine not_countable_iff.mp (fun ht => ?_)
    obtain ⟨b,hb,d⟩ := (h.and_eventually
      (eventually_countable_forall.mpr (fun c : t => fresh_avoid c.val.val.countable))).exists
    let i := (⟨b,hb⟩ : Subtype P)
    have e : t = insert i t :=
      g.2 (g.1.insert (fun c hc _ => Or.inr (d ⟨c,hc⟩))) (Set.subset_insert _ _)
    have hi : i ∈ t := by rw [e]; exact Set.mem_insert ..
    obtain ⟨x,hx⟩ := b.infinite.nonempty
    exact Set.disjoint_left.mp (d ⟨i,hi⟩) hx hx
  · exact (g.1 b.property c.property (ne ∘ Subtype.ext)).elim id (fun d => Disjoint.symm d)

lemma fresh_family {P : Block I → Prop} (h : ∃ᶠ b in fresh I, P b)
    (α : Type) [Countable α] :
    ∃ b : α → Block I, (∀ i, P (b i)) ∧ Pairwise fun i k => Disjoint (b i).s (b k).s := by
  obtain ⟨J,b,_,g,d⟩ := fresh_harvest h
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat α
  let e := (Infinite.natEmbedding J) ∘ f
  have he : Function.Injective e := (Infinite.natEmbedding J).injective.comp hf
  exact ⟨b ∘ e,fun _ => g _,fun _ _ ne => d (he.ne ne)⟩

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
