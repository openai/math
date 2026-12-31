module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Reverse
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree
import OAI.NumberTheory.Langlands.Finset.Direct
import OAI.NumberTheory.Langlands.LengthRanked

/-!
## Rank laws via reversed evaluation
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}

variable {S : Arith} (r : Reversal R S) (Q : PrimePlaces S)

theorem eval_rank_link (s : Finset (Box L)) (w : ℝ) :
    R.rank (s.sup (fun B ↦ (t.evG B w).range)).obj =
      ((t.rev r Q).T w).rank - S.rank (s.inf (fun B ↦ ((t.rev r Q).evG B w).ker)).obj := by
  have h : r.cut (s.sup (fun B ↦ (t.evG B w).range)) =
      s.inf (fun B ↦ ((t.rev r Q).evG B w).ker) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert _ _ _ ih => rw [Finset.sup_insert, Finset.inf_insert, r.cut_sup, r.cut_range, ih, rev_evG]
  rw [← h, r.rank_cut]
  change _ = (r.bundle (t.T w)).rank - _
  rw [r.rank_bundle]
  exact (sub_sub_cancel _ _).symm

theorem Valid.rankLaws_of_eval (ht : t.Valid)
    (eval : ∀ (s : Finset (Box L)) (_hd : (s : Set (Box L)).PairwiseDisjoint (·.band.region))
      {w}, 0 ≤ w →
      R.rank (s.sup (fun B ↦ (t.evG B w).range)).obj = t.mult * min w (∑ B ∈ s, B.mass)) :
    t.RankLaws := by
  have one (B : Box L) {w} (h : 0 ≤ w) :
      R.rank (t.evG B w).range.obj = t.mult * min w B.mass := by
    simpa using eval {B} (by simp) h
  refine ⟨eval, ?_, ?_, ?_⟩
  · intro s hd w hw
    have e := eval s hd ((Finset.sum_nonneg fun B _ => B.mass_pos.le).trans hw)
    rw [min_eq_right hw, Finset.mul_sum] at e
    refine Finset.supIndep_of_sum_le_rk_sup (Sb.rk_bot _)
      (le_trans (Finset.sum_le_sum fun B _ => ?_) e.ge)
    rw [← ht.rankS B w]
    exact (len R.G).rk_le_src (t.evG B w)
  · intro B w h
    have r := one B (B.mass_pos.le.trans h)
    rw [min_eq_right h, ← ht.rankS B w] at r
    exact (len_faithful R.G).monic_of_rk r
  · intro B w h k
    have r := one B h
    rw [min_eq_left k, ← ht.rank h] at r
    exact (len_faithful R.G).epic_of_rk r

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
