module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.Bisque
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.FurnaceWorld
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.FurnaceGroups
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Kiln.KilnGrouped

/-! # Height, restriction and evaluation of prints -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
open Arith EN
attribute [local instance] Stock.evalPure

variable [HaveSun] [Equipment] {K : LabelKit} {o : Loom K} {B : Base}
    [Full B.R] [Stock B.R] {S : Stage B o} (h : S.Valid)

variable {A : Lab K}

theorem height (t) (x : State h.draft.sky.gen A) :
    B.R.rowCost (h.draft.gen t x) = ↑t.val * h.draft.sky.height x := by
  have := h.world Empty.elim (fun i => i.elim)
  exact (h.kiln.worldPool o.grid Empty.elim).height_rep x t

theorem solar (t) (v : B.R.Place) (x : State h.draft.sky.gen A) :
    v.canSun (h.draft.gen t x) = h.draft.loc t v (h.draft.sky.sun v x) :=
  congrArg (fun z => (h.loc v).stamp z) (((h.lamp v).stable o.grid).rep_solar t x).symm

theorem restrict (t) {u v : B.R.Place} (a : v.SectorOf u) (x : State (h.draft.sky.loc u) A) :
    u.res v (h.draft.loc t u x) = h.draft.loc t v (h.draft.sky.res v x) := by
  have := h.groups
  exact (h.stamp_res a _).symm.trans
    (congrArg (fun z => (h.loc v).stamp z) (h.kiln.rep_res o.grid a x t).symm)

variable {v : B.R.Place}

theorem reg_iff (t) (x : State (h.draft.sky.loc v) A) :
    h.draft.sky.reg x ↔ ∃ M, ∀ᵐ e ∂v.law,
      dist (v.sections.rep (h.draft.loc t v x) e) 0 ≤ M :=
  (((h.tile v).smooth o.grid).reg_iff x t).trans (h.pixels_reg _)

theorem sections (t) (x : State (h.draft.sky.loc v) A) (hx : h.draft.sky.reg x) :
    v.sections.Good (h.draft.loc t v x) :=
  ((h.tile v).smooth o.grid).smooth hx t

theorem eval (t) (e : v.Eval) (x : State (h.draft.sky.loc v) A) (hx : h.draft.sky.reg x) :
    v.sections.rep (h.draft.loc t v x) e = h.draft.fiber t e (h.draft.sky.eval e x) := by
  have H := (h.tile v).smooth o.grid
  exact ((h.guard v).stamp_image (H.smooth hx t) e).symm.trans
    (congrArg (fun z => (h.fiber e).stamp z) (H.report_eval e hx t).symm)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
