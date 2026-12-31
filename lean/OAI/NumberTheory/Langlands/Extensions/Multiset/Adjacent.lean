module

public import OAI.NumberTheory.Langlands.Extensions.Multiset.Paired
import OAI.NumberTheory.Langlands.Extensions.Multiset.Exterior

/-!
# Adjacent contacts
-/

public section

namespace OAI.NumberTheory.Langlands.Extensions.Multiset
open _root_.Multiset
open Extensions

lemma firstN_succ {R : Type*} [LinearOrder R] [Zero R] (s : Multiset R)
    {i} (hi : i < s.card) :
    s.firstN (i+1) = s.orderStat i ::ₘ s.firstN i := by
  rw [firstN, firstN, min_eq_left hi, min_eq_left hi.le, tabulate_add]
  rw [add_comm]
  rfl

variable {R α : Type*} [LinearOrder R] [AddCommGroup R]
  {s : Multiset α} {x y : α → R} {X Y : Multiset R}

/-- With contact on either side of an entry, the second measurement is forced
on every preimage of that entry (even if repeated). -/
lemma Paired.adjacent (h : s.Paired x y X Y)
    {i} (hi : i < (s.map x).card)
    (h₁ : (s.map x).lowSum i = X.lowSum i)
    (h₂ : (s.map x).lowSum (i+1) = X.lowSum (i+1))
    {a} (ha : a ∈ s) (he : x a = (s.map x).orderStat i) :
    y a = Y.orderStat i := by
  have hlo := firstN_le (s.map x) (i+1)
  rw [firstN_succ _ hi, ← he] at hlo
  obtain ⟨u, hu⟩ := exists_cons_of_mem ha
  have hlo' : (s.map x).firstN i ≤ u.map x := by
    nth_rw 2 [hu] at hlo
    simpa using hlo
  obtain ⟨t, ht, hm⟩ := exists_le_map_eq hlo'
  have hc : i = t.card := by rw [← card_map x t, hm, card_firstN, min_eq_left hi.le]
  subst i
  have hts : a ::ₘ t ≤ s := by simpa [hu]
  have hy := h.low ((le_cons_self _ _).trans hts) (by rw [hm]; exact h₁)
  have hy' := h.low hts (by
    rw [card_cons, map_cons, he, hm, ← firstN_succ _ hi]; exact h₂)
  rwa [card_cons, lowSum_succ, map_cons, sum_cons, hy, add_comm, add_right_inj] at hy'

end OAI.NumberTheory.Langlands.Extensions.Multiset
