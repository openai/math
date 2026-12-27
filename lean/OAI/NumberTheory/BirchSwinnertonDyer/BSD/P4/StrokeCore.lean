module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Mixing
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.BaseOver

/-!
# Horizontal local marking columns

These are rational, depth zero and switch-compatible, with projection
given by the unit column. Construction uses the wire scalar seed and
horizontal insertions on pins. At infinity, one has an integral
refinement (`Marking.inkAt`).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Wide.Band.Local
variable {C : Context} {X Y : Ribbon} {v : Place ℚ} {U U' : Log.Raw C.R.A}

lemma map_toQ (x : ((X.wide C).band v).Local U)
    (m : X.wide C ⟶ Y.wide C) :
    (x.map (m.localMap v)).toQ = x.toQ.map (m.toQ.localMap v) :=
  x.map_push C.Q _ _ _

lemma pre_toQ (x : ((X.wide C).band v).Local U) (f : U' ⟶ U) :
    (x.pre f).toQ = x.toQ.pre (C.Q.map f) :=
  x.pre_push C.Q _ _

end BSD.P4.Wide.Band.Local

namespace BSD.P4.Marking

open P3.Raw Wide Ribbon
variable {C : Context} {X X' : Ribbon}
variable {Y : Primary} (B : Marking Y)

private noncomputable abbrev SparkQ (D : Sheet C) (X : Ribbon) (p : Nat.Primes) :
    ((X.tag 1).flake C p).Local D.lamp.rational :=
  ((D.spark (X.tag 1)).view (.finite p)).toQ

/-- The local marking column in the primary system. -/
noncomputable def stroke (D : Sheet C) (X : Ribbon) (q : ℝ) (v : Place ℚ) :
    (((X.prim B.E q).wideQ C).band v).Local D.lamp.rational := by
  cases v with
  | infinite v =>
    have : v = ratInf := Subsingleton.elim ..
    subst v
    exact (B.inkAt D X q).toQ
  | finite p =>
    exact Classical.epsilon ((B.bleach C p X q).Dyes (SparkQ D X p))

lemma stroke_dyes (D : Sheet C) (hx : X.Valid C) (q : ℝ) (p) :
    (B.bleach C p X q).Dyes (((D.spark (X.tag 1)).view (.finite p)).toQ)
      (B.stroke D X q (.finite p)) :=
  Classical.epsilon_spec (((B.bright C p).regular hx q).dyes (D.spark_depth ..).toQ)

lemma stroke_arch (D : Sheet C) (X : Ribbon) (q : ℝ) :
    B.stroke D X q (.infinite ratInf) = (B.inkAt D X q).toQ := by
  rfl

lemma stroke_depth (D : Sheet C) (hx : X.Valid C) (q : ℝ) (v) :
    (B.stroke D X q v).Depth 0 := by
  cases v with
  | infinite v =>
    rw [show v = ratInf from Subsingleton.elim .., stroke_arch]
    exact (B.inkAt_depth D hx q).toQ
  | finite p => exact (B.stroke_dyes D hx q p).y_depth

/-- Formula at any nonpositive depth. -/
lemma stroke_bleach (D : Sheet C) (hx : X.Valid C) (q : ℝ) (p) {k : ℝ} (hk : k ≤ 0) (l : ℝ) :
    (B.stroke D X q (.finite p)).app ((B.stroke_depth D hx ..).mono hk) l =
      C.Q.map (((D.spark (X.tag 1)).view (.finite p)).app ((D.spark_depth ..).mono hk) l) ≫
        B.bleach C p X q k l := by
  rw [(B.stroke_dyes D hx q p).app hk]
  apply congrArg (· ≫ _)
  exact Band.Local.push_app C.Q _ ((D.spark_depth ..).mono hk) l

lemma stroke_pi (D : Sheet C) (hx : X.Valid C) :
    (e : X.base = D) → ∀ (q : ℝ) (v),
    -- Retain the sheet hypothesis for a uniform API with the other laws.
    (B.stroke D X q v).map
      ((arrow C (X.prim B.E q) (X.prim .unit q) B.π.hom.matrix).toQ.localMap v) =
      (D.white X q).toQ.view v := by
  intro _ q v
  cases v with
  | infinite v =>
    rw [show v = ratInf from Subsingleton.elim .., stroke_arch, ← Band.Local.map_toQ, inkAt_pi B D hx]
    rfl
  | finite p =>
    refine ((B.stroke_dyes D hx q p).projects ((B.bright C p).projects hx q)).trans ?_
    exact (Band.Local.map_toQ ..).symm

lemma stroke_res {D D' : Sheet C} (d : D ≤ D')
    (hx : X.Valid C) (hx' : X'.Valid C)
    (e : X.base = D) (e' : X'.base = D')
    (s : X.star ≤ X'.star) {q q' : ℝ} (w : X.star.CanSwitch X'.star q q') (v) :
    (B.stroke D X q v).map ((res C (X.prim B.E q) (X'.prim B.E q')).toQ.localMap v) =
      (B.stroke D' X' q' v).pre (C.Q.map (Sheet.spread d)) := by
  cases v with
  | infinite v =>
    rw [show v = ratInf from Subsingleton.elim .., stroke_arch, stroke_arch, ← Band.Local.map_toQ,
        B.inkAt_res d hx hx' e e' s w, Band.Local.pre_toQ]
  | finite p =>
    set k := min 0 (- (X.prim B.E q).charge (X'.prim B.E q') (.finite p))
    have d' : X.base ≤ X'.base := by rw [e,e']; exact d
    apply (B.stroke_dyes D hx q p).switch (k := k) (min_le_left ..)
      ((B.bright C p).square hx hx' s d' w (le_neg.mpr (min_le_right ..)))
    have e := congrArg (fun x => x.view (.finite p))
      (Sheet.spark_res d (Sheet.grants_tag hx e) (Sheet.grants_tag hx' e') s)
    rw [goFlake, ← Band.Local.map_toQ, ← Global.map_view, e, Global.pre_view, Band.Local.pre_toQ]
    exact (B.stroke_dyes D' hx' q' p).pre _

lemma stroke_over (D : Sheet C) (hx : X.Valid C) (e : X.base = D) (q : ℝ) (v) :
    (B.stroke D X q v).Over (C.inBlockQ (X.axes C)) := by
  have hb := Ribbon.Valid.frame_over (C := C) (show (X.prim B.E q).Valid C from hx.tag _)
  cases v with
  | infinite v =>
    rw [show v = ratInf from Subsingleton.elim .., stroke_arch]
    exact (B.inkAt_over D hx e q).baseChange _ (fun _ => id) (hb.band _)
  | finite p =>
    have s : (D.spark (X.tag 1)).Over (C.inBlock (X.axes C)) := by
      rw [← D.white_out hx 0]
      exact (D.white_over hx e 0).map (unitOut_over hx _) (Ribbon.Valid.frame_over (C := C) (hx.tag _))
    have st := s.view (Ribbon.Valid.frame_over (C := C) (hx.tag 1)) (.finite p)
    refine .of_one_app ((hb.band _).baseChange _ (fun _ => id)) (B.stroke_depth D hx ..) fun l => ?_
    rw [B.stroke_bleach D hx q p le_rfl]
    exact Log.Proj.Hom.over.comp (fun i j => st.app _ l i j) ((B.bright C p).over hx _ _ _)

lemma stroke_app_over (D : Sheet C) (hx : X.Valid C) (e : X.base = D) (q : ℝ) (v)
    {k} (h : (B.stroke D X q v).Depth k) (l : ℝ) :
    ((B.stroke D X q v).app h l).over (C.inBlockQ (X.axes C)) :=
  (B.stroke_over D hx e q v).app h l

lemma stroke_same (D : Sheet C)
    (hx : X.Valid C) (hx' : X'.Valid C)
    (e : X.base = D) (e' : X'.base = D)
    (s : X.star ≤ X'.star) {q q' : ℝ} (w : X.star.CanSwitch X'.star q q') (v) :
    (B.stroke D X q v).map ((res C (X.prim B.E q) (X'.prim B.E q')).toQ.localMap v) =
      B.stroke D X' q' v := by
  rw [B.stroke_res le_rfl hx hx' e e' s w, Sheet.spread_refl, C.Q.map_id]
  exact Band.Local.pre_id _

end BSD.P4.Marking

end OAI.NumberTheory.BirchSwinnertonDyer
