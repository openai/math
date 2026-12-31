module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrintMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PrintZero
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileTrace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.BundleMove
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Evaluating a printed shift isomorphism

If a generic isomorphism is visible both ways, with budgets split
with opposite costs −t, t where t ≥ 0, its cheap direction prints
on any window like growth by t, up to isomorphisms.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} {v : R.Place}

private theorem eval_trans (A : R.Bundle) (e : v.Eval) (a b t : ℝ)
    (ht : 0 ≤ t) (hw : t ≤ width a b) :
    e.len ((v.reduce a b).map (v.trans 0 t A.obj)).range.obj =
      (width a b - t) * A.rank := by
  obtain ⟨h,k⟩ := v.reduce_rightExact a b (v.proj_exact ht A.obj) (v.proj_epic _ _ _)
  let f := (v.reduce a b).map (v.trans 0 t A.obj)
  let g := (v.reduce a b).map (v.proj 0 t A.obj)
  have ex : ExactA f.range.incl g := by
    apply (ExactA.epi_seq f.factor_epic).mp
    rw [f.factor_incl]
    exact h
  have eq := e.len_exact (v.isLocal_reduce a b _) ⟨f.range.incl_monic, ex, k⟩
  let := TraceKit.proved R
  have min_eq : max (min (b-a) (t-0)) 0 = t := by
    rw [sub_zero]
    refine le_antisymm (max_le (min_le_right ..) ht) ?_
    rcases le_max_iff.mp hw with k | k
    · exact le_max_of_le_left (le_min k le_rfl)
    · exact le_max_of_le_right k
  rw [e.len_reduce, v.rk_shift, ← A.rank_eq_rk,
    TraceKit.len_reduce, TraceKit.trace_reduce, TraceKit.trace_bundle,
    min_eq, mul_comm A.rank] at eq
  rw [sub_mul, eq, add_sub_cancel_right]

private theorem mirror_zero (v : R.Place) (A : R.Bundle) :
    v.Mirror A (A.twist (v.twist 0)) (.refl _) :=
  have s : (v.twist 0).Split v 0 := Twist.split_path _
  ⟨(A.to_twist _).printable_of_le s.neg (by simp),
   (A.from_twist _).printable_of_le s le_rfl⟩

private theorem mirror_shift {A B : R.Bundle} (g : IsoA A.gen B.gen) {D : R.Twist}
    (x : A.Budget B g.hom D) (y : B.Budget A g.inv (-D))
    {t} (s : D.Split v (-t)) :
    v.Mirror (A.twist (v.twist t)) B g := by
  have p : (A.twist (v.twist t)).Budget B g.hom (D + v.twist t) :=
    Bundle.budget_twist_left.mpr (by rwa [add_sub_cancel_right])
  have q : B.Budget (A.twist (v.twist t)) g.inv (-D + -(v.twist t)) :=
    Bundle.budget_twist_right.mpr (by rwa [add_assoc, neg_add_cancel, add_zero])
  have w : (v.twist t).Split v t := Twist.split_path t
  exact ⟨p.printable_of_le (s.add w) (by simp), q.printable_of_le (s.neg.add w.neg) (by simp)⟩

theorem eval_print {A B : R.Bundle} (g : IsoA A.gen B.gen) {D : R.Twist}
    (x : A.Budget B g.hom D) (y : B.Budget A g.inv (-D))
    {t} (s : D.Split v (-t)) (e : v.Eval) (a b : ℝ)
    (ht : 0 ≤ t) (hw : t ≤ width a b) :
    e.len (v.printMap a b A B g.hom).range.obj =
      (width a b - t) * A.rank := by
  let X := A.twist (v.twist 0)
  let Y := A.twist (v.twist t)
  have l : v.Mirror A X (.refl _) := mirror_zero v A
  have r : v.Mirror Y B g := mirror_shift g x y s
  let j : Mor X.obj Y.obj := v.trans 0 t A.obj
  have pj := v.printable_map X Y j
  have eq : X.map Y j = aid _ := v.map_trans ht A
  have p : v.printMap a b A B g.hom =
      (l.printIso a b).hom ≫ₐ
        (v.reduce a b).map j ≫ₐ (r.printIso a b).hom := by
    rw [← v.print_map a b X Y,
      show (r.printIso a b).hom = v.printMap a b Y B g.hom from rfl,
      show (l.printIso a b).hom = v.printMap a b A X (IsoA.refl _).hom from rfl,
      ← print_seq _ _ pj r.hom, ← print_seq _ _ l.hom (pj.seq r.hom),
      eq]
    change _ = v.printMap a b A B (aid _ ≫ₐ aid _ ≫ₐ g.hom)
    rw [Mor.aid_seq, Mor.aid_seq]
  rw [← eval_trans A e a b t ht hw, ← e.eLength_toReal, ← e.eLength_toReal]
  change (e.eLength.rk _).toReal = (e.eLength.rk _).toReal
  rw [p, e.eLength.rk_epic_seq (l.printIso a b).hom_epic,
      e.eLength.rk_seq_monic _ (r.printIso a b).hom_monic]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
