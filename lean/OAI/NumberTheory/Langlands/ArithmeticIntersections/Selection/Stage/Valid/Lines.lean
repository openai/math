module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Stock
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage
public import OAI.NumberTheory.Langlands.LMS.Rail.Guard.RailEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SunClear
import OAI.NumberTheory.Langlands.RailBasic
public import OAI.NumberTheory.Langlands.LMS.Solar.CenterSolar
public import OAI.NumberTheory.Langlands.EN.Compass.CompassSolar

/-! # Specialized rails -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
open Arith EN
attribute [local instance] Stock.evalPure

variable [HaveSun] {K : LabelKit} {o : Loom K} {B : Base}
    [Full B.R] [Stock B.R] {S : Stage B o} (h : S.Valid)
include h

theorem dist_sun (v : B.R.Place) (A) (s t) :
    dist (v.canSun (S.line A s)) (v.canSun (S.line A t)) = dist (S.line A s) (S.line A t) :=
  v.dist_sun_clear (Stock.theory _ (fun _ _ e => (e rfl).elim)).toGood (S.proto.neutral _)
    (h.clear ..) (h.clear ..)

theorem loc (v : B.R.Place) :
    v.system.Rail S.proto.toSGFun (fun A r => v.canSun (S.line A r)) := by
  refine h.rail.map v.canSun ?_
  intro A s t
  rw [h.dist_sun, h.dist_sun]
  exact h.rail.line A s t

variable [Equipment]

theorem fiber {v : B.R.Place} (e : v.Eval) :
    e.system.Rail S.proto.toSGFun (fun A r => e.canSun (S.line A r)) := by
  refine h.rail.map e.canSun ?_
  intro A s t
  rw [e.dist_canSun_eq (h.dist_sun ..), e.dist_canSun_eq (h.dist_sun ..)]
  exact h.rail.line A s t

theorem guard (v : B.R.Place) :
    LMS.Rail.Guard v.sections (h.loc v) h.fiber where
  line A := ⟨(h.loc v).line A, fun e => (h.fiber e).line A, fun _ => v.good_canSun _,
    fun _ e => v.rep_canSun e _⟩
  speed _ _ := by rw [LMS.Solar.dist_zero, LMS.Solar.dist_zero]
  segment := Stock.segment

/-- Specialization on the rail geometry. -/
def sun (v : B.R.Place) : Solar h.rail.geo (h.loc v).geo :=
  Compass.Maps.solar (S := v.canSun.centerSolar _) (fun _ _ => rfl)

theorem stamp_sun (v : B.R.Place) {A} (x : State h.rail.geo A) :
    (h.loc v).stamp (h.sun v x) = v.canSun (h.rail.stamp x) := rfl

def ray {v : B.R.Place} (e : v.Eval) : Solar h.rail.geo (h.fiber e).geo :=
  Compass.Maps.solar (S := e.canSun.centerSolar _) (fun _ _ => rfl)

theorem stamp_ray {v : B.R.Place} (e : v.Eval) {A} (x : State h.rail.geo A) :
    (h.fiber e).stamp (h.ray e x) = e.canSun (h.rail.stamp x) := rfl

theorem image_sun {v : B.R.Place} (e : v.Eval) {A} (x : State h.rail.geo A) :
    (h.guard v).image (h.sun v x) e = h.ray e x := by
  have hm : (h.guard v).Smooth (h.sun v x) := v.good_canSun _
  rw [← (h.fiber e).stamp.inj, (h.guard v).stamp_image hm, h.stamp_sun,
    v.rep_canSun, h.stamp_ray]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage.Valid
