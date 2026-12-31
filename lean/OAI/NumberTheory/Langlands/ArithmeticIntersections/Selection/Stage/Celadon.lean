module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.Bisque
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Dyadic

/-! # Dyadic chains of ambient prints -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage
open Arith

variable {K : LabelKit} {o : Loom K} {B : Base}
    [LengthComplete B.R.G] (S : Stage B o)

def link (A) (t : Time) (n : ℕ) :
    (S.row (t.dyadic (n+1)) A * S.row (t.dyadic (n+1)) A).Iso (S.row (t.dyadic n) A) :=
  (S.square (t.dyadic n)).iso A

variable {S} {A : Lab K}

theorem Woven.isSquare {L : LMS B.R.B} {x : ∀ t, L (S.row t A)} (hx : S.Woven x)
    (t : Time) :
    L.IsSquare (S.link A t) (fun n => x (t.dyadic n)) :=
  fun n => hx.square (t.dyadic n)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
open Arith EN
attribute [local instance] Stock.evalPure

variable [HaveSun] [Equipment] {K : LabelKit} {o : Loom K} {B : Base}
    [Full B.R] [Stock B.R] {S : Stage B o} (h : S.Valid)
open ProbabilityTheory

variable {A : Lab K} {v : B.R.Place}

theorem repGen (t : Time) (x : State h.draft.sky.gen A) :
    B.R.generic.IsReplicated (S.link A t) (fun n => h.draft.gen (t.dyadic n) x) where
  square := (h.wovenGen x).isSquare t
  rk _ := Print.rk_image _ _
  gaussian _ := h.dye.clean_rep (R := o.grid) x _

theorem repFiber (t : Time) (e : v.Eval) (x : State (h.draft.sky.fiber e) A) :
    e.system.IsReplicated (S.link A t) (fun n => h.draft.fiber (t.dyadic n) e x) where
  square := (h.wovenFiber e x).isSquare t
  rk _ := Print.rk_image _ _
  gaussian _ := (h.tile v).clean_report o.grid e x _

theorem genLaw (t) (x y : State h.draft.sky.gen A) :
    displacement (h.draft.gen t x) (h.draft.gen t y) =
      gaussianReal 0 (t.val * dist x y ^ 2).toNNReal := by
  have hg := (h.repGen t x).isGaussian_displacement (h.repGen t y) Stock.generic 0
  rw [Time.dyadic] at hg
  simpa [Print.rk_image,Print.dist_sq] using displacement_eq_gaussianReal hg

theorem fiberLaw (t) (e : v.Eval) (x y : State (h.draft.sky.fiber e) A) :
    displacement (h.draft.fiber t e x) (h.draft.fiber t e y) =
      gaussianReal 0 (t.val * dist x y ^ 2).toNNReal := by
  have hg := (h.repFiber t e x).isGaussian_displacement (h.repFiber t e y) (Stock.eval e) 0
  rw [Time.dyadic] at hg
  simpa [Print.rk_image,Print.dist_sq] using displacement_eq_gaussianReal hg

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
