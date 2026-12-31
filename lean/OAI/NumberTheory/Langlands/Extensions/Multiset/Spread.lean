module

public import OAI.NumberTheory.Langlands.Extensions.Multiset.Sums
import OAI.NumberTheory.Langlands.Extensions.Multiset.Exterior
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Majorization of differences under matchings
-/

public section

namespace OAI.NumberTheory.Langlands.Extensions.Multiset
open _root_.Multiset
open Extensions

variable {α : Type*} [LinearOrder α] [AddCommGroup α] {s t : Multiset α}

@[simp] lemma card_spread : s.spread.card = s.card := card_tabulate

@[simp] lemma sum_spread : s.spread.sum = 0 := by
  rw [spread, sum_tabulate, Finset.sum_sub_distrib, Finset.sum_range_reflect, sub_self]

variable [IsOrderedAddMonoid α]

lemma orderStat_spread {i} (hi : i < s.card) :
    s.spread.orderStat i = s.orderStat i - s.orderStat (s.card - 1 - i) :=
  orderStat_tabulate
    (fun _ _ h hj ↦ sub_le_sub (orderStat_mono h hj)
      (orderStat_mono (Nat.sub_le_sub_left h _) (by omega))) hi

lemma lowSum_spread (k) : s.spread.lowSum k = s.lowSum k - s.highSum k := by
  rcases le_total k s.card with h|h
  · rw [lowSum_eq (show k ≤ s.spread.card by simpa), lowSum_eq h, highSum_eq h,
      ← Finset.sum_range_reflect (fun i ↦ s.orderStat (s.card - k + i)),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    rw [Finset.mem_range] at hi
    rw [orderStat_spread (by omega), show s.card - 1 - i = s.card - k + (k - 1 - i) by omega]
  · rw [lowSum_of_ge h, highSum_of_ge h, lowSum_of_ge (by simpa), sum_spread, sub_self]

lemma MajorizedBy.spread (h : s.MajorizedBy t) : s.spread.MajorizedBy t.spread := by
  refine ⟨by simpa using h.card_eq, by simp, fun k ↦ ?_⟩
  rw [lowSum_spread, lowSum_spread]
  exact sub_le_sub (h.low k) (h.high k)

/-- Given two readings with the same spectrum, the differences (in matched order)
are majorized by pairing the spectrum against its reversal. -/
lemma differences_majorizedBy {β : Type*} {u : Multiset β} {f g : β → α}
    (hf : u.map f = s) (hg : u.map g = s) :
    (u.map (fun i ↦ f i - g i)).MajorizedBy s.spread := by
  let t := u.map (fun i ↦ f i - g i)
  apply MajorizedBy.of_low
  · simp [← hf]
  · rw [sum_map_sub, hf, hg, sub_self, sum_spread]
  intro k hk
  obtain ⟨v, hv, he⟩ := exists_le_map_eq (firstN_le t k)
  have hc : v.card = k := by simpa [show k ≤ t.card from hk] using congrArg card he
  change _ ≤ (t.firstN k).sum
  rw [lowSum_spread, ← he, sum_map_sub]
  have h₁ : v.map f ≤ s := hf ▸ map_le_map hv
  have h₂ : v.map g ≤ s := hg ▸ map_le_map hv
  simpa [hc] using sub_le_sub (lowSum_le_sum h₁) (sum_le_highSum h₂)

end OAI.NumberTheory.Langlands.Extensions.Multiset
