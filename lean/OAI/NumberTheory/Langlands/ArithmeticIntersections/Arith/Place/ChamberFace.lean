module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ChamberTrace
public import OAI.NumberTheory.Langlands.RawPP.JoinScene

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowShadow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LineCoherence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.EquivExact

/-!
# The chamber as a join scene

Subobjects of a bundle can be projected to any window. Projection is
surjective, also after passage to evaluation chambers.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : R.Place)

private theorem shift_equiv (b) : (v.shift b).IsEquiv :=
  .of_inverse (v.shiftCancel b).symm
    ((v.shiftMulIso (neg_add_cancel b)).trans v.shiftUnitIso)

public theorem surjective_reduce_sub (a b) (X : R.C) :
    Function.Surjective ((v.reduce a b).sub (X := X)) := by
  intro U
  obtain ⟨S,hS⟩ := (shift_equiv v b).sub_surjective ((v.proj a b X).pull U)
  refine ⟨S, ?_⟩
  rw [← v.proj_push_shift_sub, hS, (v.proj_epic a b X).push_pull]

namespace Eval

variable [RankQuotients.{0}] {v} (e : v.Eval) (a b : ℝ)

@[expose] public def faceScene : R.obj.pp.toRawPP.JoinScene (e.chamber a b).toRawPP where
  val := e.face a b
  surj {A} := (e.Q a b).surj.comp (v.surjective_reduce_sub a b A.obj)
  sup {A} p q := by
    have h := (v.reduce_rightExact a b).sub_sup (X := A.obj) p q
    refine (congrArg ((e.Q a b).app (X := A)) h).trans ?_
    exact (e.Q a b).app_sup _ _
  map {A B} f p := by
    change e.face a b ((R.obj.map f).push p) = _
    rw [face, (v.reduce_rightExact ..).sub_push]
    exact (e.Q a b).app_map f _

public theorem faceScene_val {A : R.B} (U : Sb A.obj) :
    (e.faceScene a b).val U = e.face a b U := rfl

end Eval

public theorem exists_redMark (t : ℝ) (A : R.B) :
    ∃ U : Sb A.obj, ∀ a b, (v.reduce a b).sub U = v.redMark a b t A := by
  let d := max t 0
  have hd : 0 ≤ d := le_max_right ..
  refine ⟨(v.trans (-d) 0 A.obj ≫ₐ (v.shiftUnit A.obj).hom).range, fun a b => ?_⟩
  change _ = (v.slide a (b-d) a b A.obj).range
  rw [← v.proj_push_shift_sub, (v.shift_exact b).sub_range, AF.map_seq,
    ← v.shiftMul_zero_add, v.shift_trans (show -d + b = b - d by linarith)
      (zero_add b) (neg_nonpos.mpr hd), (v.shiftMul _ _).hom_epic.range_seq,
    ← Mor.range_seq, ← v.proj_slide le_rfl (sub_le_self _ hd),
    (v.proj_epic _ _ _).range_seq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
