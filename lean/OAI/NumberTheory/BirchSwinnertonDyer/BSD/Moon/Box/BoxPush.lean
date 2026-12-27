module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.PushSeed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Ops
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Gen

/-!
# Raw direct image
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Moon

open Plate

namespace Box

variable {X Y Z : Land} {A C : Box X} {f : Y ⟶ X} {B B' B'' : Box Y}
  {e : (pull f A).raw B} {i : ℤ}

namespace RawCart

variable (h : RawCart f e)

include h

/-- Section bijection. -/
def sec : A.sec.Hom B.sec :=
  h.closed.sec.comp (A.res f)

theorem sec_def (s : A.sec) : h.sec s = rs e (A.res f s) := rfl

@[simp] theorem sec_apply (s : A.sec) (y) : h.sec s y = e y (s (f y)) := rfl

theorem bijective_sec : Function.Bijective h.sec :=
  (bijective_atOne.of_comp_iff h.sec).mp <|
    bijective_atOne.comp (h.bij (constant X ℤ))

theorem sec_natural {p : (pull f C).raw B'} (k : RawCart f p)
    {u : A.raw C} {v : B.raw B'} (sq : p.comp (rp f u) = v.comp e) (s : A.sec) :
    k.sec (rs u s) = rs v (h.sec s) :=
  sec.ext fun y ↦ congrArg (fun w ↦ w y (s (f y))) sq

theorem vanishes (v : B.RawVanishes i) : A.RawVanishes i := by
  rw [← singlepart_zero] at *
  apply h.cancel
  rw [rp_singlepart, ← singlepart_comp₀ h.closed.deg, v, raw.zero_comp, map_zero, raw.comp_zero]

theorem single (v : B.RawSingle i) : A.RawSingle i := by
  rw [← singlepart_rid] at *
  apply h.cancel
  rw [rp_singlepart, ← singlepart_comp₀ h.closed.deg, v, raw.rid_comp, rp_rid, raw.comp_rid]

theorem ge (v : B.RawGE i) : A.RawGE i :=
  rawGE_iff.mpr fun _ hj ↦ h.vanishes (rawGE_iff.mp v hj)

theorem le (v : B.RawLE i) : A.RawLE i :=
  rawLE_iff.mpr fun _ hj ↦ h.vanishes (rawLE_iff.mp v hj)

theorem zeroD (v : B.RawZeroD) : A.RawZeroD := by
  rw [← differential_zero]
  apply h.cancel
  rw [map_zero, raw.comp_zero]
  refine raw.ext' fun y a ↦ ?_
  exact ((h.closed.hom y).d_apply₀ a).symm.trans (v y _)

end RawCart

/-- Direct image, not derived. -/
def push (f : Y ⟶ X) (B : Box Y) : Box X :=
  (exists_rawCart f B).choose

/-- Counit. -/
def revPush (f : Y ⟶ X) (B : Box Y) : (pull f (push f B)).raw B :=
  (exists_rawCart f B).choose_spec.choose

theorem cartPush (f : Y ⟶ X) (B : Box Y) : RawCart f (revPush f B) :=
  (exists_rawCart f B).choose_spec.choose_spec

theorem closed_revPush (f : Y ⟶ X) (B : Box Y) : (revPush f B).Closed 0 :=
  (cartPush f B).closed

variable (f)

/-- On maps. -/
def pushMap : (B.raw B').Hom ((push f B).raw (push f B')) :=
  (cartPush f B').lift.comp (closed_revPush f B).pre

theorem RawMap.Closed.pushMap {u : B.raw B'} (d : u.Closed i) : (pushMap f u).Closed i :=
  ⟨(Box.pushMap f).deg₀ d.deg, (Box.pushMap f).cycle d.cyc⟩

theorem rev_pushMap (u : B.raw B') :
    (revPush f B').comp (rp f (pushMap f u)) = u.comp (revPush f B) :=
  (cartPush f B').fac _

theorem rev_pushMap_assoc (u : B.raw B') (w : A.raw (push f B)) :
    (revPush f B').comp (rp f ((pushMap f u).comp w)) =
      u.comp ((revPush f B).comp (rp f w)) := by
  rw [raw.rp_comp, ← raw.comp_assoc, rev_pushMap, raw.comp_assoc]

theorem pushMap_rid (B : Box Y) :
    pushMap f (rid B) = rid (push f B) := by
  apply (cartPush f B).cancel
  rw [rev_pushMap, raw.rid_comp, rp_rid, raw.comp_rid]

theorem pushMap_comp (u : B'.raw B'') (v : B.raw B') :
    pushMap f (u.comp v) = (pushMap f u).comp (pushMap f v) := by
  apply (cartPush f B'').cancel
  rw [rev_pushMap, rev_pushMap_assoc, rev_pushMap, raw.comp_assoc]

theorem pushMap_lift (u : B.raw B') (w : (pull f A).raw B) :
    (pushMap f u).comp ((cartPush f B).lift w) = (cartPush f B').lift (u.comp w) := by
  apply (cartPush f B').cancel
  rw [rev_pushMap_assoc, RawCart.fac, RawCart.fac]

theorem pushMap_singlepart (B : Box Y) (i) :
    pushMap f (B.singlepart i) = (push f B).singlepart i := by
  apply (cartPush f B).cancel
  rw [rev_pushMap, rp_singlepart, singlepart_comp₀ (closed_revPush f B).deg]

theorem pushMap_differential (B : Box Y) :
    pushMap f B.differential = (push f B).differential := by
  apply (cartPush f B).cancel
  rw [rev_pushMap]
  exact raw.ext' fun y a ↦ ((closed_revPush f B).hom y).d_apply₀ a

theorem rev_pushMap_apply (u : B.raw B') (y a) :
    revPush f B' y (pushMap f u (f y) a) = u y (revPush f B y a) :=
  congrArg (fun w ↦ w y a) (rev_pushMap f u)

/-- Unit. -/
def pushUnit (A : Box X) : A.raw (push f (pull f A)) :=
  (cartPush f _).lift (rid (pull f A))

theorem closed_pushUnit (A : Box X) : (pushUnit f A).Closed 0 :=
  (cartPush f _).closed_lift (closed_rid _)

@[simp] theorem rev_pushUnit (A : Box X) :
    (revPush f (pull f A)).comp (rp f (pushUnit f A)) = rid (pull f A) :=
  (cartPush f _).fac _

theorem pushMap_unit (u : (pull f A).raw B) :
    (pushMap f u).comp (pushUnit f A) = (cartPush f B).lift u := by
  rw [pushUnit, pushMap_lift, raw.comp_rid]

@[simp] theorem pushMap_rev_unit (B : Box Y) :
    (pushMap f (revPush f B)).comp (pushUnit f (push f B)) = rid (push f B) := by
  rw [pushMap_unit, RawCart.lift_self]

theorem pushUnit_natural (u : A.raw C) :
    (pushUnit f C).comp u = (pushMap f (rp f u)).comp (pushUnit f A) := by
  rw [pushMap_unit, pushUnit, ← RawCart.lift_comp, raw.rid_comp]

variable {f}

theorem rawCart_iff (d : e.Closed 0) :
    RawCart f e ↔ ((cartPush f B).lift e).Bij :=
  ⟨(cartPush f B).lift_bij,
    fun h ↦ (cartPush f B).fac e ▸ (cartPush f B).pre ((cartPush f B).closed_lift d) h⟩

variable (f)

theorem RawGE.push (v : B.RawGE i) : (push f B).RawGE i :=
  (cartPush f B).ge v

theorem RawLE.push (v : B.RawLE i) : (push f B).RawLE i :=
  (cartPush f B).le v

theorem RawSingle.push (v : B.RawSingle i) : (push f B).RawSingle i :=
  (cartPush f B).single v

theorem RawVanishes.push (v : B.RawVanishes i) : (push f B).RawVanishes i :=
  (cartPush f B).vanishes v

theorem RawZeroD.push (v : B.RawZeroD) : (push f B).RawZeroD :=
  (cartPush f B).zeroD v

end Box
end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
