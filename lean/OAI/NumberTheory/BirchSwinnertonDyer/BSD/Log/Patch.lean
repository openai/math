module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Relax
public import Mathlib.Data.Set.Card

/-!
# Gluing VP arrows

We can construct arrows satisfying raw (pointwise) constraints by
working on finite partitions or with relaxed budgets. For example in
scalar descent this allows working with fixed numbers of live axes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log

variable {I : Type} {A : Type*}

/-- A family of finite sets of uniformly bounded cardinality. -/
def BoundedCard (s : I → Set A) : Prop :=
  ∃ n : ℕ, ∀ i, (s i).encard ≤ n

namespace BoundedCard

variable {s t : I → Set A}

lemma mono (ht : BoundedCard t) (h : ∀ i, s i ⊆ t i) : BoundedCard s :=
  ht.imp fun _ hn i => (Set.encard_mono (h i)).trans (hn i)

lemma union (hs : BoundedCard s) (ht : BoundedCard t) :
    BoundedCard (fun i => s i ∪ t i) := by
  obtain ⟨n, hn⟩ := hs
  obtain ⟨m, hm⟩ := ht
  refine ⟨n+m, fun i => ?_⟩
  rw [Nat.cast_add]
  exact (Set.encard_union_le ..).trans (add_le_add (hn i) (hm i))

lemma finite (hs : BoundedCard s) (i) : (s i).Finite := by
  obtain ⟨_, hn⟩ := hs
  exact Set.finite_of_encard_le_coe (hn i)

lemma emb {a : Set A} {n : ℕ} (h : a.encard = n) :
    ∃ k : Fin n ↪ A, Set.range k = a := by
  have : Finite a := Set.finite_of_encard_le_coe h.le
  have hc : Nat.card a = n := by
    rw [Nat.card_coe_set_eq, Set.ncard_def, h]
    simp
  let e := (Finite.equivFinOfCardEq hc).symm
  refine ⟨⟨_, Subtype.val_injective.comp e.injective⟩, ?_⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨i, rfl⟩; exact (e i).property
  · intro x hx
    exact ⟨_, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩

lemma partition (hs : BoundedCard s) :
    ∃ (n : ℕ) (tag : I → Fin (n+1)), ∀ t : Fin (n+1),
      ∃ k : {i // tag i = t} → Fin t.val ↪ A, ∀ i, Set.range (k i) = s i := by
  obtain ⟨n, hn⟩ := hs
  choose m hm hmn using fun i => (Set.encard_le_coe_iff.mp (hn i)).2
  let tag i : Fin (n+1) := ⟨m i, Nat.lt_succ_of_le (hmn i)⟩
  refine ⟨n, tag, fun t => ?_⟩
  suffices ∀ i : {i // tag i = t}, ∃ k : Fin t.val ↪ A, Set.range k = s i from Classical.skolem.mp this
  rintro ⟨i, rfl⟩
  exact emb (hm i)

lemma window (hs : BoundedCard s) :
    ∃ (n : ℕ) (k : I → Fin n ↪ A), ∀ i, s i ⊆ Set.range (k i) := by
  obtain ⟨n, hn⟩ := hs
  rcases le_total (n : ℕ∞) (Set.univ : Set A).encard with h | h
  · have : ∀ i, ∃ k : Fin n ↪ A, s i ⊆ Set.range k := by
      intro i
      obtain ⟨t, ht, _, he⟩ :=
        Set.exists_superset_subset_encard_eq (Set.subset_univ _) (hn i) h
      obtain ⟨k, rfl⟩ := emb he
      exact ⟨_, ht⟩
    exact ⟨n, Classical.skolem.mp this⟩
  · obtain ⟨m, hm⟩ := (Set.finite_of_encard_le_coe h).exists_encard_eq_coe
    obtain ⟨k, hk⟩ := emb hm
    exact ⟨m, fun _ => k, fun i => (Set.subset_univ _).trans hk.ge⟩

end BoundedCard

namespace VP

open CategoryTheory

variable {R : Type*} [Ring R] {L : Plot R} {b : Budget I} {S : I → Subring R}
variable {X Y : VP L b S}
variable (P : ∀ i, (X.raw i ⟶ Y.raw i) → Prop)

/-- Construct an arrow on a finite partition. -/
lemma exists_hom_partition {κ : Type*} [Finite κ] (tag : I → κ)
    (h : ∀ a : κ, ∃ f :
      (reindex (Subtype.val (p := fun i => tag i = a))).obj X ⟶ (reindex Subtype.val).obj Y,
      ∀ i, P i.val (f.raw i)) :
    ∃ f : X ⟶ Y, ∀ i, P i (f.raw i) := by
  choose f hf using h
  let g (i) : X.raw i ⟶ Y.raw i := (f (tag i)).raw ⟨i,rfl⟩
  have hg : Good X Y g := by
    apply Good.cover (fun a => {i | tag i = a}) (fun i => ⟨_, rfl⟩)
    intro a
    have e : (fun i : {i // tag i = a} => g i) = (f a).raw := by
      funext i
      rcases i with ⟨i,rfl⟩; rfl
    erw [e]
    exact (f a).good
  exact ⟨⟨g, fun i => (f _).over ⟨i,rfl⟩, hg⟩, fun i => hf _ ⟨i,rfl⟩⟩

open Filter

/-- Construct an arrow after allowing polynomial relaxation. -/
lemma exists_hom_relax
    (h : ∀ᶠ c in b.relax, ∀ hc : b.Le c, ∃ f : (relax hc).obj X ⟶ (relax hc).obj Y,
      ∀ i, P i (f.raw i)) :
    ∃ f : X ⟶ Y, ∀ i, P i (f.raw i) := by
  obtain ⟨c, ⟨hcb, hbc⟩, h⟩ := (b.relax_equiv.and h).exists
  obtain ⟨f,hf⟩ := h hbc
  exact ⟨(relax hcb).map f, hf⟩

/-- Construct an arrow using a finite window with exact range.
Applied to one or several varying twists, s can be taken to be the union
of their live sets. -/
lemma exists_hom_window {s : I → Set A} (hs : BoundedCard s)
    (h : ∀ {J : Type} (g : J → I) {n} (k : J → Fin n ↪ A),
      (∀ j, Set.range (k j) = s (g j)) →
      ∃ f : (reindex g).obj X ⟶ (reindex g).obj Y, ∀ j, P (g j) (f.raw j)) :
    ∃ f : X ⟶ Y, ∀ i, P i (f.raw i) := by
  obtain ⟨_,tag,ht⟩ := hs.partition
  apply exists_hom_partition P tag
  intro t
  obtain ⟨k,hk⟩ := ht t
  exact h _ k hk

end VP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
