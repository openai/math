module

public import OAI.NumberTheory.Langlands.Extensions.Multiset.Order
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Defs

/-!
# Extremal sums
-/

public section

namespace OAI.NumberTheory.Langlands.Extensions.Multiset
open _root_.Multiset
open Extensions

variable {α β : Type*} [LinearOrder α] [AddCommGroup α] {s t : Multiset α} {k : ℕ}

lemma sum_orderStat (s : Multiset α) :
    ∑ i ∈ Finset.range s.card, s.orderStat i = s.sum := by
  rw [← sum_tabulate, tabulate_orderStat]

lemma lowSum_eq (h : k ≤ s.card) :
    s.lowSum k = ∑ i ∈ Finset.range k, s.orderStat i := by
  rw [lowSum, firstN, min_eq_left h, sum_tabulate]

lemma highSum_eq (h : k ≤ s.card) :
    s.highSum k = ∑ i ∈ Finset.range k, s.orderStat (s.card - k + i) := by
  rw [highSum, lastN, min_eq_left h, sum_tabulate]

lemma lowSum_of_ge (h : s.card ≤ k) : s.lowSum k = s.sum := by
  rw [lowSum, firstN_of_ge h]

lemma highSum_of_ge (h : s.card ≤ k) : s.highSum k = s.sum := by
  rw [highSum, lastN_of_ge h]

@[simp] lemma lowSum_zero : s.lowSum 0 = 0 := by simp [lowSum]

@[simp] lemma highSum_zero : s.highSum 0 = 0 := by simp [highSum]

lemma lowSum_add_highSum (s : Multiset α) (k) :
    s.lowSum k + s.highSum (s.card - k) = s.sum := by
  rw [lowSum, highSum, ← sum_add, firstN_add_lastN_sub]

lemma highSum_eq_sub (s : Multiset α) (k) :
    s.highSum k = s.sum - s.lowSum (s.card - k) := by
  rw [eq_sub_iff_add_eq, add_comm, lowSum, highSum, ← sum_add, firstN_sub_add_lastN]

lemma lowSum_succ (s : Multiset α) (k) : s.lowSum (k + 1) = s.lowSum k + s.orderStat k := by
  obtain hk|hk := lt_or_ge k s.card
  · rw [lowSum_eq hk, lowSum_eq hk.le, Finset.sum_range_succ]
  · rw [lowSum_of_ge (hk.trans k.le_succ), lowSum_of_ge hk, orderStat_of_ge hk, add_zero]

lemma lowSum_one (s : Multiset α) : s.lowSum 1 = s.orderStat 0 := by
  rw [lowSum_succ, lowSum_zero, zero_add]

lemma highSum_one (s : Multiset α) : s.highSum 1 = s.orderStat (s.card - 1) := by
  rcases eq_or_ne s 0 with rfl|hne
  · rw [highSum_of_ge (by simp), orderStat_of_ge (by simp), sum_zero]
  rw [highSum_eq (card_pos.mpr hne)]
  simp

lemma ext_lowSum (h : s.card = t.card)
    (he : ∀ k ≤ s.card, s.lowSum k = t.lowSum k) : s = t := by
  refine ext_orderStat h (fun i hi ↦ ?_)
  have hi' := he (i + 1) hi
  rwa [lowSum_succ, lowSum_succ, he i hi.le, add_right_inj] at hi'

section

variable [IsOrderedAddMonoid α]

lemma lowSum_le_sum (h : t ≤ s) : s.lowSum t.card ≤ t.sum := by
  rw [lowSum_eq (card_le_card h), ← t.sum_orderStat]
  exact Finset.sum_le_sum fun i hi ↦ orderStat_le_of_le h (Finset.mem_range.mp hi)

lemma eq_firstN (h : t ≤ s) (hs : s.lowSum t.card = t.sum) :
    t = s.firstN t.card := by
  have hle := card_le_card h
  rw [lowSum_eq hle, ← t.sum_orderStat] at hs
  refine ext_orderStat (by simp [hle]) (fun i hi ↦ ?_)
  rw [orderStat_firstN (by omega)]
  exact ((Finset.sum_eq_sum_iff_of_le (fun i hi ↦
    orderStat_le_of_le h (Finset.mem_range.mp hi))).mp hs i (Finset.mem_range.mpr hi)).symm

lemma sum_le_highSum (h : t ≤ s) : t.sum ≤ s.highSum t.card := by
  have hr := lowSum_le_sum (Multiset.sub_le_self s t)
  rw [card_sub h] at hr
  rw [highSum_eq_sub, le_sub_iff_add_le]
  calc
    _ ≤ t.sum + (s - t).sum := by gcongr
    _ = s.sum := by rw [← sum_add, add_comm, Multiset.sub_add_cancel h]

lemma eq_lastN (h : t ≤ s) (hs : s.highSum t.card = t.sum) :
    t = s.lastN t.card := by
  apply add_left_cancel (a := s.firstN (s.card - t.card))
  rw [firstN_sub_add_lastN, ← card_sub h, ← eq_firstN (Multiset.sub_le_self s t), Multiset.sub_add_cancel h]
  apply add_right_cancel (b := t.sum)
  rw [← sum_add, Multiset.sub_add_cancel h, ← hs, highSum_eq_sub, card_sub h]
  exact add_sub_cancel _ _

end

lemma lowSum_map [LinearOrder β] [AddCommGroup β] (f : α →+ β) (hf : Monotone f)
    (s : Multiset α) (k) : (s.map f).lowSum k = f (s.lowSum k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [lowSum_succ, ih, lowSum_succ, f.map_add]
    rcases lt_or_ge k s.card with h|h
    · rw [orderStat_map _ hf h]
    · rw [orderStat_of_ge (by simpa using h), orderStat_of_ge h, f.map_zero]

namespace MajorizedBy

@[refl] lemma refl (s : Multiset α) : s.MajorizedBy s := ⟨rfl, rfl, fun _ ↦ le_rfl⟩

lemma trans {u : Multiset α} (h : s.MajorizedBy t) (h' : t.MajorizedBy u) : s.MajorizedBy u :=
  ⟨h.card_eq.trans h'.card_eq, h.sum_eq.trans h'.sum_eq, fun k ↦ (h'.low k).trans (h.low k)⟩

lemma antisymm (h : s.MajorizedBy t) (h' : t.MajorizedBy s) : s = t :=
  ext_lowSum h.card_eq fun k _ ↦ le_antisymm (h'.low k) (h.low k)

lemma of_low (hc : s.card = t.card) (hs : s.sum = t.sum)
    (h : ∀ k ≤ s.card, t.lowSum k ≤ s.lowSum k) : s.MajorizedBy t := by
  refine ⟨hc, hs, fun k ↦ ?_⟩
  rcases le_total k s.card with h'|h'
  · exact h k h'
  · rw [lowSum_of_ge h', lowSum_of_ge (hc.ge.trans h'), hs]

lemma high [IsOrderedAddMonoid α] (h : s.MajorizedBy t) (k) : s.highSum k ≤ t.highSum k := by
  rw [highSum_eq_sub, highSum_eq_sub, h.sum_eq, h.card_eq]
  exact sub_le_sub_left (h.low _) _

end MajorizedBy

end OAI.NumberTheory.Langlands.Extensions.Multiset
