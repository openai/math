module

public import OAI.NumberTheory.Langlands.Extensions.Multiset.Sums
public import Mathlib.Data.Multiset.Powerset

/-!
# Extremal sums and exterior powers
-/

public section

namespace OAI.NumberTheory.Langlands.Extensions.Multiset
open _root_.Multiset
open Extensions

variable {α β : Type*}

/-- A sub-multiset of the image lifts. -/
lemma exists_le_map_eq {f : α → β} {s : Multiset α} {t : Multiset β}
    (h : t ≤ s.map f) : ∃ u ≤ s, u.map f = t := by
  have hm : t ∈ (s.map f).powersetCard t.card := mem_powersetCard.mpr ⟨h, rfl⟩
  rw [powersetCard_map] at hm
  obtain ⟨u, hu, he⟩ := mem_map.mp hm
  exact ⟨u, (mem_powersetCard.mp hu).1, he⟩

lemma count_powersetCard_of_disjoint [DecidableEq α] {t u : Multiset α}
    (h : Disjoint t u) : ((t + u).powersetCard t.card).count t = 1 := by
  induction u using Multiset.induction_on with
  | empty => simp [powersetCard_self]
  | @cons a u ih =>
    rw [disjoint_cons_right] at h
    rw [add_cons]
    have hi := ih h.2
    generalize t.card = n at hi ⊢
    cases n with
    | zero => simpa only [powersetCard_zero_left] using hi
    | succ n =>
      rw [powersetCard_cons, count_add, hi]
      have hz : (((t+u).powersetCard n).map (a ::ₘ ·)).count t = 0 := by
        rw [count_eq_zero]
        intro hm
        obtain ⟨v, -, rfl⟩ := mem_map.mp hm
        exact h.1 (mem_cons_self _ _)
      simp [hz]

lemma count_map_of_unique [DecidableEq α] [DecidableEq β] {s : Multiset α} {f : α → β}
    {x : α} (h : ∀ y ∈ s, f x = f y → x = y) :
    (s.map f).count (f x) = s.count x := by
  have he : s.filter (fun y ↦ f x = f y) = s.filter (fun y ↦ x = y) :=
    filter_congr fun y hy ↦ ⟨h y hy, congrArg f⟩
  rw [count_map, he]
  simpa using (count_map id s x).symm

variable [LinearOrder α] [AddCommGroup α] {s : Multiset α} {k : ℕ}

lemma lowSum_mem (h : k ≤ s.card) :
    s.lowSum k ∈ (s.powersetCard k).map sum :=
  mem_map.mpr ⟨_, mem_powersetCard.mpr ⟨firstN_le s k, by simp [h]⟩, rfl⟩

lemma highSum_mem (h : k ≤ s.card) :
    s.highSum k ∈ (s.powersetCard k).map sum :=
  mem_map.mpr ⟨_, mem_powersetCard.mpr ⟨lastN_le s k, by simp [h]⟩, rfl⟩

variable [IsOrderedAddMonoid α]

lemma lowSum_le {x} (hx : x ∈ (s.powersetCard k).map sum) :
    s.lowSum k ≤ x := by
  obtain ⟨t, ht, rfl⟩ := mem_map.mp hx
  obtain ⟨ht', rfl⟩ := mem_powersetCard.mp ht
  exact lowSum_le_sum ht'

lemma le_highSum {x} (hx : x ∈ (s.powersetCard k).map sum) :
    x ≤ s.highSum k := by
  obtain ⟨t, ht, rfl⟩ := mem_map.mp hx
  obtain ⟨ht', rfl⟩ := mem_powersetCard.mp ht
  exact sum_le_highSum ht'

lemma HasBreak.count_lowSum (hb : s.HasBreak k) (h : k ≤ s.card) :
    ((s.powersetCard k).map sum).count (s.lowSum k) = 1 := by
  rw [lowSum, count_map_of_unique]
  · have hc := count_powersetCard_of_disjoint hb.disjoint
    rwa [firstN_add_lastN_sub, card_firstN, min_eq_left h] at hc
  · intro t ht he
    obtain ⟨ht', rfl⟩ := mem_powersetCard.mp ht
    exact (eq_firstN ht' he).symm

lemma HasBreak.count_highSum (hb : s.HasBreak k) :
    ((s.powersetCard (s.card - k)).map sum).count (s.highSum (s.card - k)) = 1 := by
  rw [highSum, count_map_of_unique]
  · have hc := count_powersetCard_of_disjoint hb.disjoint.symm
    rwa [add_comm, firstN_add_lastN_sub, card_lastN, min_eq_left (Nat.sub_le ..)] at hc
  · intro t ht he
    obtain ⟨ht', hc⟩ := mem_powersetCard.mp ht
    rw [← hc] at he ⊢
    exact (eq_lastN ht' he).symm

end OAI.NumberTheory.Langlands.Extensions.Multiset
