module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrintMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistAway

/-!
# Budgets and vanishing in a window
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {v : R.Place} {A B : R.Bundle} {f : Mor A.gen B.gen}
  {D : R.Twist} {a b t : ℝ}

lemma Bundle.Budget.printable_of_le (h : A.Budget B f D) (d : D.Split v t) (ht : t ≤ 0) :
    v.Printable A B f := by
  rcases d.cover with ⟨E,hE,k⟩
  refine ⟨E,hE,h.mono <| k.trans <| add_le_of_nonpos_left ?_⟩
  exact (v.twist_mono ht).trans_eq v.twist_zero

private lemma Place.reduce_inc_width :
    (v.reduce a b).map (Twist.inc <| v.twist_nonneg (v.killed_window a b).1) = 0 := by
  have k := v.killed_window a b
  rw [Place.twist_inc k.1]
  change (v.reduce a b).map (v.lineUnit.inv ≫ₐ v.step 0 (width a b)) = 0
  rw [AF.map_seq]
  suffices H : (v.reduce a b).map (v.step 0 (width a b)) = 0 by rw [H, Mor.seq_zero]
  rw [Place.reduce_map, ← (tBraid _ _).hom_monic.cancel, Mor.zero_seq, tBraid_nat]
  exact (congrArg (Mor.seq _) k.2).trans (Mor.seq_zero _ _)

lemma Bundle.reduce_grow_width (A : R.Bundle) :
    (v.reduce a b).map (A.grow <| v.twist_nonneg (v.killed_window a b).1) = 0 := by
  rw [Bundle.grow_eq, AF.map_seq]
  refine Eq.trans (congrArg (Mor.seq _) ?_) (Mor.seq_zero _ _)
  rw [Place.reduce_map, ← (tAssoc _ _ _).hom_monic.cancel, Mor.zero_seq, tAssoc_nat]
  rw [← Place.reduce_map, Place.reduce_inc_width]
  exact (congrArg (Mor.seq _) ((tLeft _).map_zero ..)).trans (Mor.seq_zero _ _)

lemma Bundle.Budget.print_eq_zero (h : A.Budget B f D) (d : D.Split v t)
    (ht : t ≤ -width a b) : v.printMap a b A B f = 0 := by
  let E := v.twist (width a b)
  have k : 0 ≤ E := v.twist_nonneg (v.killed_window a b).1
  have H : (A.twist E).Budget B f (D + E) := by
    rw [budget_twist_left, add_sub_cancel_right]
    exact h
  have p := H.printable_of_le (d.add (Twist.split_path _)) (by linarith)
  have q := Place.print_seq a b (v.printable_map A (A.twist E) (A.grow k)) p
  rw [Place.print_map, reduce_grow_width, Mor.zero_seq, map_grow] at q
  exact (congrArg (v.printMap a b A B) (Mor.aid_seq f).symm).trans q

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
