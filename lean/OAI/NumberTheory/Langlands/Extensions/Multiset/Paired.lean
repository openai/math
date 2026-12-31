module

public import OAI.NumberTheory.Langlands.Extensions.Multiset.Sums

/-!
# Linking two polygons at contact
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Extensions.Multiset
open _root_.Multiset
open Extensions

variable {R α : Type*} [LinearOrder R] [AddCommGroup R]

/-- Two real-valued measurements on a multiset; whenever the first
reaches a majorizing polygon, the second also reaches its majorizing
polygon on the **same submultiset**. -/
structure Paired (s : Multiset α) (x y : α → R) (X Y : Multiset R) : Prop where
  left : (s.map x).MajorizedBy X
  right : (s.map y).MajorizedBy Y
  low {t : Multiset α} (ht : t ≤ s) :
    (t.map x).sum = X.lowSum t.card → (t.map y).sum = Y.lowSum t.card

namespace Paired

variable {s t : Multiset α} {x y : α → R} {X Y : Multiset R} (h : s.Paired x y X Y)
include h

lemma high (ht : t ≤ s) (he : (t.map x).sum = X.highSum t.card) :
    (t.map y).sum = Y.highSum t.card := by
  obtain ⟨u, rfl⟩ := exists_add_of_le ht
  have hx := h.left.sum_eq
  have hy := h.right.sum_eq
  rw [Multiset.map_add, sum_add] at hx hy
  rw [highSum_eq_sub, ← h.left.card_eq, card_map, card_add, Nat.add_sub_cancel_left] at he
  have he' := h.low le_add_self
    (add_left_cancel (hx.trans (eq_sub_iff_add_eq.mp he).symm))
  rw [highSum_eq_sub, ← h.right.card_eq, card_map, card_add, Nat.add_sub_cancel_left,
    ← he', ← hy, add_sub_cancel_right]

variable [IsOrderedAddMonoid R]

lemma low_eq (ht : t ≤ s) (he : (t.map x).sum = X.lowSum t.card) :
    (t.map y).sum = (s.map y).lowSum t.card ∧
    (t.map y).sum = Y.lowSum t.card ∧ t.map y = (s.map y).firstN t.card := by
  have hu := h.low ht he
  have hlo : (s.map y).lowSum (t.map y).card = (t.map y).sum :=
    (lowSum_le_sum (map_le_map ht)).antisymm (by rw [hu, card_map]; exact h.right.low _)
  exact ⟨by simpa using hlo.symm, hu, by simpa using eq_firstN (map_le_map ht) hlo⟩

end Paired

end OAI.NumberTheory.Langlands.Extensions.Multiset
