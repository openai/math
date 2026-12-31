module

public import OAI.NumberTheory.Langlands.Extensions.Multiset.Sums
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Square deviation and strict majorization
-/

public section

namespace OAI.NumberTheory.Langlands.Extensions.Multiset
open _root_.Multiset
open Extensions

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  {s t : Multiset R}

omit [IsStrictOrderedRing R] in
lemma sum_sq_orderStat (s : Multiset R) (c : R) :
    ∑ i ∈ Finset.range s.card, (s.orderStat i - c)^2 =
      (s.map (fun x ↦ (x - c)^2)).sum := by
  have h := congrArg (fun u : Multiset R ↦ (u.map (fun x ↦ (x - c)^2)).sum) s.tabulate_orderStat
  simpa only [map_tabulate, sum_tabulate] using h

namespace MajorizedBy

open Finset (sum_range_sub)

lemma sq_diff_bound (h : s.MajorizedBy t) (c : R) :
    ∑ i ∈ Finset.range s.card, (s.orderStat i - t.orderStat i)^2 ≤
      (t.map (fun x ↦ (x - c)^2)).sum - (s.map (fun x ↦ (x - c)^2)).sum := by
  -- Summation by parts
  let B (j) := 2 * (s.orderStat j - c) * (s.lowSum j - t.lowSum j)
  have hz : s.lowSum s.card = t.lowSum s.card := by
    rw [lowSum_of_ge le_rfl, lowSum_of_ge h.card_eq.ge, h.sum_eq]
  calc
    _ ≤ ∑ i ∈ Finset.range s.card, ((t.orderStat i - c)^2 - (s.orderStat i - c)^2
          + (B (i+1) - B i)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.mem_range] at hi
      have hn : 0 ≤ (s.orderStat (i+1) - s.orderStat i) *
          (s.lowSum (i+1) - t.lowSum (i+1)) := by
        rcases (show i + 1 ≤ s.card from hi).lt_or_eq with hi'|he
        · exact mul_nonneg (sub_nonneg.mpr (orderStat_mono i.le_succ hi'))
            (sub_nonneg.mpr (h.low _))
        · rw [he, hz, sub_self, mul_zero]
      dsimp only [B]
      rw [lowSum_succ, lowSum_succ] at hn ⊢
      linarith only [hn]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_range_sub, sum_sq_orderStat s c,
        ← sum_sq_orderStat t c, ← h.card_eq]
      simp [B, hz]

lemma sum_sq_le (h : s.MajorizedBy t) (c : R) :
    (s.map (fun x ↦ (x - c)^2)).sum ≤ (t.map (fun x ↦ (x - c)^2)).sum :=
  sub_nonneg.mp ((Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans (h.sq_diff_bound c))

lemma sum_sq_eq_iff (h : s.MajorizedBy t) (c : R) :
    (s.map (fun x ↦ (x - c)^2)).sum = (t.map (fun x ↦ (x - c)^2)).sum ↔ s = t := by
  constructor
  · intro he
    have hd := h.sq_diff_bound c
    rw [he, sub_self] at hd
    refine ext_orderStat h.card_eq (fun i hi ↦ ?_)
    by_contra hn
    exact hd.not_gt (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i, Finset.mem_range.mpr hi, sq_pos_of_ne_zero (sub_ne_zero.mpr hn)⟩)
  · rintro rfl; rfl

end MajorizedBy

end OAI.NumberTheory.Langlands.Extensions.Multiset
