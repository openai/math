module

public import Mathlib.Data.Set.Countable
public import Mathlib.Algebra.Group.End
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Countable axis supports

Fragmentation for unrestricted permutations of an uncountable type and a small
API for invariance with respect to pointwise stabilizers of countable sets of axes.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Support

open Set Equiv Function

variable {A G : Type*} [Group G]

/-- Fixed under every relabeling fixing s pointwise on axes A. -/
def Fixed {X : Type*} (axis : G →* Perm A) (act : G →* Perm X)
    (s : Set A) (x : X) : Prop :=
  ∀ g, (∀ i ∈ s, axis g i = i) → act g x = x

namespace Fixed

variable {axis : G →* Perm A} {s t u : Set A}

section

variable [Uncountable A]

private lemma mk_lt (hs : s.Countable) : Cardinal.mk s < Cardinal.mk A := by
  have := hs.to_subtype
  exact Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_mk

/-- Simultaneously prescribe on s and fix t. -/
private lemma patch (ha : Surjective axis) (hs : s.Countable) (ht : t.Countable)
    (hd : Disjoint s t) (f : A → A) (hf : Injective f)
    (hc : ∀ i ∈ s, f i ∉ t) :
    ∃ g : G, (∀ i ∈ s, axis g i = f i) ∧ (∀ i ∈ t, axis g i = i) := by
  classical
  let p (i : (s ∪ t : Set A)) := if (i : A) ∈ s then f i else (i : A)
  have hp : Injective p := by
    intro i j h
    apply Subtype.ext
    unfold p at h
    split at h <;> split at h
    · exact hf h
    · exact (hc _ ‹_› (h.symm ▸ j.property.resolve_left ‹_›)).elim
    · exact (hc _ ‹_› (h ▸ i.property.resolve_left ‹_›)).elim
    · exact h
  obtain ⟨e, he⟩ := Cardinal.extend_function_of_lt ⟨p, hp⟩ (mk_lt (hs.union ht)) ⟨.refl _⟩
  obtain ⟨g, rfl⟩ := ha e
  refine ⟨g, fun i hi => ?_, fun i hi => ?_⟩
  · simpa [p,hi] using he ⟨i, Or.inl hi⟩
  · simpa [p, disjoint_right.mp hd hi] using he ⟨i, Or.inr hi⟩

/-- Fix t while moving s\t off u. -/
lemma move_diff (ha : Surjective axis) (hs : s.Countable) (ht : t.Countable)
    (hu : u.Countable) :
    ∃ g : G, (∀ i ∈ t, axis g i = i) ∧ ∀ i ∈ s \ t, axis g i ∉ u := by
  obtain ⟨e⟩ := Cardinal.eq.mp
    (Cardinal.mk_compl_of_infinite _ (mk_lt (ht.union hu))).symm
  obtain ⟨g,h,hg⟩ := patch ha (hs.mono sdiff_subset) ht disjoint_sdiff_self_left
    (Subtype.val ∘ e) (Subtype.val_injective.comp e.injective)
    (fun i _ hi => (e i).property (Or.inl hi))
  refine ⟨g,hg, fun i hi => ?_⟩
  rw [h i hi]
  exact fun hii => (e i).property (Or.inr hii)

/-- Fix t while moving s off u, given t and u disjoint. -/
lemma move (ha : Surjective axis) (hs : s.Countable) (ht : t.Countable)
    (hu : u.Countable) (hd : Disjoint t u) :
    ∃ g : G, (∀ i ∈ t, axis g i = i) ∧ Disjoint (axis g '' s) u := by
  obtain ⟨g,hg,h⟩ := move_diff ha hs ht hu
  refine ⟨g,hg,disjoint_left.mpr ?_⟩
  rintro _ ⟨i,hi,rfl⟩
  by_cases hit : i ∈ t
  · rw [hg i hit]
    exact disjoint_left.mp hd hit
  · exact h _ ⟨hi,hit⟩

end

variable {X Y : Type*} {act : G →* Perm X} {act' : G →* Perm Y} {x : X}

lemma mono (h : Fixed axis act s x) (hst : s ⊆ t) : Fixed axis act t x :=
  fun g hg => h g (fun i hi => hg i (hst hi))

lemma map (h : Fixed axis act s x) (f : X → Y)
    (hf : ∀ g, act' g (f x) = f (act g x)) : Fixed axis act' s (f x) :=
  fun g hg => by rw [hf g, h g hg]

lemma eq_of_agree (h : Fixed axis act s x) {g k : G}
    (ha : ∀ i ∈ s, axis g i = axis k i) : act g x = act k x := by
  have ht : ∀ i ∈ s, axis (k⁻¹*g) i = i := fun i hi => by simp [ha i hi]
  apply (act k)⁻¹.injective
  simpa using h _ ht

lemma image (h : Fixed axis act s x) (g : G) : Fixed axis act (axis g '' s) (act g x) := by
  intro k hk
  have ha : ∀ i ∈ s, axis (k*g) i = axis g i :=
    fun i hi => by simpa using hk _ ⟨i,hi,rfl⟩
  simpa using h.eq_of_agree ha

lemma image_iff (g : G) :
    Fixed axis act (axis g '' s) (act g x) ↔ Fixed axis act s x := by
  refine ⟨fun h => ?_, fun h => h.image _⟩
  simpa [image_image] using h.image g⁻¹


/-- Fixed over countable s and t implies fixed over the intersection. -/
lemma inter [Uncountable A] (ha : Surjective axis) (hs : s.Countable) (ht : t.Countable)
    (hx : Fixed axis act s x) (hy : Fixed axis act t x) :
    Fixed axis act (s ∩ t) x := by
  intro g hg
  obtain ⟨k,hk,hm⟩ := move_diff ha ht hs (hs.union (hs.image (axis g)))
  have hy' : Fixed axis act (axis k '' t) x := hx k hk ▸ hy.image k
  have hd : Disjoint (s \ t) (axis k '' t) := by
    rw [disjoint_left]
    rintro _ ⟨hs,ht⟩ ⟨j,hj,rfl⟩
    by_cases h : j ∈ s
    · exact ht (by rwa [hk j h])
    · exact hm _ ⟨hj,h⟩ (Or.inl hs)
  have hc : ∀ i ∈ s \ t, axis g i ∉ axis k '' t := by
    rintro i ⟨his,hit⟩ ⟨j,hj,hji⟩
    by_cases h : j ∈ s
    · rw [hk j h] at hji
      have hj' := hg j ⟨h,hj⟩
      obtain rfl := (axis g).injective (hj'.trans hji)
      contradiction
    · exact hm _ ⟨hj,h⟩ (Or.inr ⟨i,his,hji.symm⟩)
  obtain ⟨r,h₁,h₂⟩ := patch ha (hs.mono sdiff_subset) (ht.image _) hd _
    (axis g).injective hc
  refine (hx.eq_of_agree (k := r) ?_).trans (hy' r h₂)
  intro i hi
  by_cases hit : i ∈ t
  · rw [hg i ⟨hi,hit⟩, h₂ i ⟨i,hit,hk i hi⟩]
  · exact (h₁ i ⟨hi,hit⟩).symm

end Fixed

/-- Extension of monotone predicates on countable sets to arbitrary sets. -/
def OnCountable (s : Set A) (p : Set A → Prop) : Prop :=
  ∃ t : Set A, t.Countable ∧ t ⊆ s ∧ p t

namespace OnCountable

variable {s t : Set A} {p q r : Set A → Prop}

lemma mono (h : OnCountable s p) (hst : s ⊆ t) : OnCountable t p := by
  obtain ⟨u,hu,hus,h⟩ := h
  exact ⟨u,hu,hus.trans hst,h⟩

lemma imp (h : OnCountable s p) (hpq : ∀ t : Set A, t.Countable → p t → q t) :
    OnCountable s q := by
  obtain ⟨t,ht,hts,h⟩ := h
  exact ⟨t,ht,hts,hpq _ ht h⟩

lemma holds (h : OnCountable s p) (hp : Monotone p) : p s := by
  obtain ⟨t,_,hts,h⟩ := h
  exact hp hts h

lemma iff (hs : s.Countable) (hp : Monotone p) :
    OnCountable s p ↔ p s :=
  ⟨fun h => h.holds hp, fun h => ⟨_,hs,Subset.rfl,h⟩⟩

lemma combine (h : OnCountable s p) (h' : OnCountable s q)
    (hp : Monotone p) (hq : Monotone q)
    (hqr : ∀ t : Set A, t.Countable → p t → q t → r t) :
    OnCountable s r := by
  obtain ⟨t,ht,hts,h⟩ := h
  obtain ⟨u,hu,hus,h'⟩ := h'
  exact ⟨_,ht.union hu, union_subset hts hus,
    hqr _ (ht.union hu) (hp subset_union_left h) (hq subset_union_right h')⟩

lemma all {ι : Type*} [Countable ι] {p : ι → Set A → Prop}
    (h : ∀ i, OnCountable s (p i)) (hp : ∀ i, Monotone (p i)) :
    OnCountable s (fun t => ∀ i, p i t) := by
  choose t ht hts h using h
  exact ⟨_, countable_iUnion ht, iUnion_subset hts,
    fun i => hp i (subset_iUnion _ i) (h i)⟩

end OnCountable

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Support
