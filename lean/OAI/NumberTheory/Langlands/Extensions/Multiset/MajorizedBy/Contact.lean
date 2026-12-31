module

public import OAI.NumberTheory.Langlands.Extensions.Multiset.Sums

/-!
# Contact inside a straight segment
-/

public section

namespace OAI.NumberTheory.Langlands.Extensions.Multiset.MajorizedBy
open _root_.Multiset
open Extensions

variable {α : Type*} [LinearOrder α] [AddCommGroup α] [IsOrderedAddMonoid α]
  {s t : Multiset α} (h : s.MajorizedBy t)
include h

/-- At a point of contact the inner polygon's right slope is at least the outer's. -/
lemma orderStat_ge_of_contact {i} (he : s.lowSum i = t.lowSum i) :
    t.orderStat i ≤ s.orderStat i := by
  have hle := h.low (i+1)
  rwa [lowSum_succ, lowSum_succ, he, add_le_add_iff_left] at hle

/-- At a point of contact the inner polygon's left slope is at most the outer's. -/
lemma orderStat_le_of_contact {i} (he : s.lowSum (i+1) = t.lowSum (i+1)) :
    s.orderStat i ≤ t.orderStat i := by
  rw [lowSum_succ, lowSum_succ] at he
  exact le_of_add_le_add_left (calc
    t.lowSum i + s.orderStat i ≤ s.lowSum i + s.orderStat i := by gcongr; exact h.low i
    _ = _ := he)

/-- If contact lies between two equal slopes, both neighboring indices are contacts. -/
lemma adjacent_contact {i} (hi : i + 1 < s.card) (ht : s.orderStat i = s.orderStat (i+1))
    (he : s.lowSum (i+1) = t.lowSum (i+1)) :
    s.lowSum i = t.lowSum i ∧ s.lowSum (i+2) = t.lowSum (i+2) := by
  have h₁ := h.orderStat_le_of_contact he
  have h₂ := h.orderStat_ge_of_contact he
  have h₃ : t.orderStat i ≤ t.orderStat (i+1) :=
    orderStat_mono i.le_succ (by rwa [← h.card_eq])
  constructor
  · rwa [lowSum_succ, lowSum_succ, h₁.antisymm ((h₃.trans h₂).trans ht.ge),
      add_left_inj] at he
  · rw [lowSum_succ, lowSum_succ t, he, h₂.antisymm ((ht.ge.trans h₁).trans h₃)]

/-- Contact inside a straight segment forces contact throughout the segment. -/
lemma contact_interval {a k b} (ha : a < k) (hb : k < b) (hb' : b ≤ s.card)
    (ht : ∀ i, a ≤ i → i < b → s.orderStat i = s.orderStat a)
    (he : s.lowSum k = t.lowSum k) {i} (hi : a ≤ i) (hi' : i ≤ b) :
    s.lowSum i = t.lowSum i := by
  have tie j (hj : a ≤ j) (hj' : j + 1 < b) : s.orderStat j = s.orderStat (j+1) :=
    (ht j hj (by omega)).trans (ht (j+1) (by omega) hj').symm
  rcases le_total i k with hik|hik
  · induction hik using Nat.decreasingInduction with
    | self => exact he
    | of_succ i hik ih =>
      exact (h.adjacent_contact (by omega) (tie i hi (by omega))
        (ih (by omega) (by omega))).1
  · induction i, hik using Nat.le_induction with
    | base => exact he
    | succ i hik ih =>
      obtain _|i := i
      · omega
      exact (h.adjacent_contact (by omega) (tie i (by omega) (by omega))
        (ih (by omega) (by omega))).2

end OAI.NumberTheory.Langlands.Extensions.Multiset.MajorizedBy
