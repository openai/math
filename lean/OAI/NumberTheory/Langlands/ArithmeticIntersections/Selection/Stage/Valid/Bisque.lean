module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid.Furnace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Draft
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Pool.PoolPrint
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-! # Selected prints -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
open Arith EN
attribute [local instance] Stock.evalPure

variable [HaveSun] [Equipment] {K : LabelKit} {o : Loom K} {B : Base}
    [Full B.R] [Stock B.R] {S : Stage B o} (h : S.Valid)

abbrev genPool := h.dye.pool o.grid

abbrev locPool (v : B.R.Place) := (h.tile v).pool o.grid

/-- Draft constructed by firing. -/
def draft : Draft S where
  sky := h.kiln.sky o.grid
  gen := h.genPool.stamp h.rail.stamp
  loc t v := (h.locPool v).stamp (h.loc v).stamp t
  fiber t {v} e := ((h.tile v).smooth o.grid).stamp e (h.fiber e).stamp t

variable {A : Lab K}

theorem wovenGen (x : State h.draft.sky.gen A) :
    S.Woven (fun t => h.draft.gen t x) :=
  h.genPool.coherent_stamp h.rail.stamp x

theorem wovenLoc (v : B.R.Place) (x : State (h.draft.sky.loc v) A) :
    S.Woven (fun t => h.draft.loc t v x) :=
  (h.locPool v).coherent_stamp (h.loc v).stamp x

theorem wovenFiber {v : B.R.Place} (e : v.Eval) (x : State (h.draft.sky.fiber e) A) :
    S.Woven (fun t => h.draft.fiber t e x) :=
  ((h.tile v).smooth o.grid).coherent_stamp e (h.fiber e).stamp x

theorem squareGen : Print.Squares h.draft.gen S.square :=
  fun t _ x => (h.wovenGen x).square t

theorem squareLoc (v) : Print.Squares (fun t => h.draft.loc t v) S.square :=
  fun t _ x => (h.wovenLoc v x).square t

theorem squareFiber {v : B.R.Place} (e : v.Eval) :
    Print.Squares (fun t => h.draft.fiber t e) S.square :=
  fun t _ x => (h.wovenFiber e x).square t

theorem line (t A) : (h.draft.gen t).line A = S.anchor t A := by
  ext r
  change h.rail.stamp (h.genPool.selector.rep t (warm 0 r)) = _
  rw [Selector.rep_warm,Selector.rep_zero]
  exact h.rail.stamp_anchor _ _

theorem lineLoc (v : B.R.Place) (t A) :
    (h.draft.loc t v).line A = fun r => v.canSun (S.anchor t A r) := by
  ext r
  change (h.loc v).stamp ((h.locPool v).selector.rep t (warm 0 r)) = _
  rw [Selector.rep_warm,Selector.rep_zero]
  exact (h.loc v).stamp_anchor _ _

theorem rate (A) : h.draft.sky.gen.rate A = o.rate A := by
  have d := (h.draft.gen 1).dist_sq (EN.anchor _ A 1) 0
  rw [← Print.line, h.line, Print.map_zero, Stage.anchor, h.speed, o.rate_part,
    dist_anchor_zero_sq] at d
  simpa using d.symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
