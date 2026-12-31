module

public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Order.Preorder.Finite

/-!
# Finite inductions along lower sets
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello


namespace Segments

variable {α : Type*} [PartialOrder α] {X s t u : Set α}

/-- A lower set relative to X. -/
structure Part (X s : Set α) : Prop where
  sub : s ⊆ X
  low : ∀ ⦃x y⦄, x ∈ X → x ≤ y → y ∈ s → x ∈ s

lemma self (X : Set α) : Part X X := ⟨.rfl,fun _ _ h _ _ => h⟩

lemma empty (X : Set α) : Part X ∅ := ⟨Set.empty_subset _,fun _ _ _ _ h => h.elim⟩

lemma whole (h : IsLowerSet s) (hX : s ⊆ X) : Part X s :=
  ⟨hX,fun _ _ _ le => h le⟩

lemma Part.lower (hs : Part X s) (hX : IsLowerSet X) : IsLowerSet s :=
  fun _ _ le hy => hs.low (hX le (hs.sub hy)) le hy

lemma Part.trans (ht : Part X t) (hs : Part t s) : Part X s :=
  ⟨hs.sub.trans ht.sub,fun _ _ hx le hy => hs.low (ht.low hx le (hs.sub hy)) le hy⟩

lemma Part.restrict (hs : Part X s) (hst : s ⊆ t) (ht : t ⊆ X) : Part t s :=
  ⟨hst,fun _ _ hx => hs.low (ht hx)⟩

/-- Can adjoin one more element, with all predecessors in s / earlier or unrelated. -/
structure Next (X s : Set α) (a : α) : Prop where
  mem : a ∈ X
  fresh : a ∉ s
  old : Part X s
  pred : ∀ ⦃x⦄, x ∈ X → x < a → x ∈ s

lemma Next.new {a : α} (h : Next X s a) : Part X (insert a s) := by
  refine ⟨Set.insert_subset h.mem h.old.sub,?_⟩
  rintro x y hx le (rfl|hy)
  · exact le.eq_or_lt.imp_right (h.pred hx)
  · exact Or.inr (h.old.low hx le hy)

lemma Next.unless {a x : α} (h : Next X s a) (hx : x ∈ s) : ¬a ≤ x :=
  fun le => h.fresh (h.old.low h.mem le hx)

lemma exists_next (hX : X.Finite) (hs : Part X s) (hne : s ≠ X) :
    ∃ a, Next X s a := by
  have hn : (X \ s).Nonempty :=
    Set.sdiff_nonempty.mpr (fun h => hne (hs.sub.antisymm h))
  obtain ⟨a,⟨ha,hf⟩,hm⟩ := hX.sdiff.exists_minimal hn
  exact ⟨a,ha,hf,hs,fun _ hx hlt => by
    by_contra hz
    exact hlt.not_ge (hm ⟨hx,hz⟩ hlt.le)⟩

lemma Part.induct (hs : Part X s) (hX : X.Finite) (P : Set α → Prop) (base : P s)
    (step : ∀ t, s ⊆ t → ∀ a, Next X t a → P t → P (insert a t)) :
    P X := by
  let G := {t | s ⊆ t ∧ Part X t ∧ P t}
  have hf : G.Finite := hX.powerset.subset (fun _ h => h.2.1.sub)
  obtain ⟨t,⟨hst,ht,pt⟩,hm⟩ := hf.exists_maximal ⟨s,.rfl,hs,base⟩
  have e : t = X := by
    by_contra ne
    obtain ⟨a,ha⟩ := exists_next hX ht ne
    have hle := Set.subset_insert a t
    exact ha.fresh (hm ⟨hst.trans hle,ha.new,step t hst a ha pt⟩ hle (Set.mem_insert ..))
  exact e ▸ pt

lemma Part.back (hs : Part X s) (hX : X.Finite) (P : Set α → Prop) (top : P X)
    (step : ∀ t, s ⊆ t → ∀ a, Next X t a → P (insert a t) → P t) :
    P s := by
  by_contra h
  exact hs.induct hX (fun t => ¬P t) h
    (fun t ht a ha => mt (step t ht a ha)) top

lemma induct (hX : X.Finite) (P : Set α → Prop) (base : P ∅)
    (step : ∀ t a, Next X t a → P t → P (insert a t)) :
    P X :=
  (empty X).induct hX P base (fun t _ => step t)

end Segments

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello
