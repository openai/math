module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.Ambient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask.StrictDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.IntRectScale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.OverBan

/-!
# Continuous strict mask operations

Real operation descends by the same projected product formula as the
integral one, with operator cost of two cuts after scaling by the size
of the multiplier label.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory BSD.P2 Probe

open Stone Privacy Vol

variable (R : Realization)

private theorem map_pair {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z} (h : Box.IsSum f g) :
    Box.IsSum (F.map f) (F.map g) := by
  obtain ⟨p,q,u,v,w,t,e⟩ := h
  exact ⟨F.map p,F.map q, by rw [← F.map_comp,u,F.map_id],
    by rw [← F.map_comp,v,F.map_zero], by rw [← F.map_comp,w,F.map_zero],
    by rw [← F.map_comp,t,F.map_id],
    by rw [← F.map_comp,← F.map_comp,← F.map_add,e,F.map_id]⟩

theorem spr : Splits (rGroup R) :=
  splits_of_IsSum _ (fun _ _ h => RGroup_mono (R.field_mono h)) fun s =>
    map_pair (Lat.archFunctor R.sat ⋙ Ban.forget ..)
      (Box.Binary.split (V := R.VDiagram) s)

variable {R} {d : Desk} {i : ℝ} {X D E : R.Rect}

/-- Projection as endomorphism. -/
def splLow (h : Box.Split i X D E) : (R.V X).arch ⟶ (R.V X).arch :=
  (h.proj R.VDiagram ≫ Box.inc R.VDiagram h.left).arch

theorem splLow_add (h : Box.Split i X D E) :
    (splLow h).hom + (splLow h.symm).hom = 𝟙 _ :=
  congrArg (fun f : (R.V X) ⟶ (R.V X) => f.arch.hom) (h.add_proj R.VDiagram)

variable {U V : R.sat.C}

theorem splLow_mem (h : Box.Split i X D E) (x : (R.V X).arch.obj U) :
    (rGroup R D).part (forgetBox R X ((splLow h).hom x)) :=
  ((rGroup R D).part_apply _).mpr
    ⟨(h.proj R.VDiagram).arch.hom x,
      (RAb.congr_apply (Subobject.ofLE_arrow ((spr R).mono h.left)) _).symm⟩

open Real


/-- Desk compatible with fixed box. -/
def Based (d : Desk) (X : R.Rect) : Prop := X d.i = d.p

namespace Based
variable (o : Based d X)
include o

theorem full : d.full (X : R.Rect) = X := d.full_self o

variable {t : ℝ}
theorem split (l : 0 ≤ t) (u : t ≤ 1) :
    Box.Split d.i (X : R.Rect) (d.low X t) (d.high X t) := by
  simpa only [o.full] using d.split (X : R.Rect) l u

theorem cut (l : 0 ≤ t) (u : t ≤ 1) (x : (R.V X).arch.obj U) :
    forgetBox R X ((splLow (o.split l u)).hom x) = lowCut (rGroup R) d t (forgetBox R X x) := by
  let h := o.split l u
  refine ((spr R).lowCut_eq l u (splLow_mem h x) ?_).symm
  have e : x - (splLow h).hom x = (splLow h.symm).hom x :=
    sub_eq_iff_eq_add'.mpr (RAb.congr_apply (splLow_add h) x).symm
  rw [← (forgetBox R X).app_sub, e]
  exact splLow_mem h.symm x

def proj (I : Arc) : (R.V X).arch ⟶ (R.V X).arch :=
  splLow (o.split I.r_nonneg I.le_one) - splLow (o.split I.nonneg I.l_le_one)

theorem proj_app (I) (x : (R.V X).arch.obj U) :
    forgetBox R X ((o.proj I).hom x) = project (rGroup R) d I (forgetBox R X x) := by
  rw [project,← o.cut I.r_nonneg I.le_one,← o.cut I.nonneg I.l_le_one,
    ← (forgetBox R X).app_sub]; rfl

end Based

abbrev decay (t : ℝ) := ENNReal.ofReal (exp (-t))

variable {r : ℝ}

theorem split_cost (h : Box.Split i X D E) (g : X.volume ≤ exp r) (t : ℝ) :
    ocost (h.proj R.VDiagram).arch (t+r) ≤ decay t := by
  refine (R.proj_cost h _).trans (ENNReal.ofReal_le_ofReal ?_)
  have hp : 1 ≤ 1 + exp (-(t+r)) := le_add_of_nonneg_right (exp_pos _).le
  rw [show -t=r + -(t+r) by ring,exp_add]
  exact mul_le_mul ((Box.volume_mono h.left).trans g)
    ((log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)) (log_nonneg hp) (exp_pos _).le

theorem splLow_cost (h : Box.Split i X D E) (g : X.volume ≤ exp r) (t : ℝ) :
    ocost (splLow h) (t+r) ≤ decay t := by
  have k := ocost_comp (h.proj R.VDiagram).arch (Box.inc R.VDiagram h.left).arch (t+r) 0
  rw [add_zero,Box.inc,R.VDiagram_ocost,add_zero] at k
  exact k.trans (split_cost h g t)

theorem exp_twice (x : ℝ) : exp x + exp x ≤ exp (x + 1) := by
  rw [exp_add,← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_pos _).le

theorem decay_twice (t : ℝ) : decay (t+1) + decay (t+1) ≤ decay t := by
  unfold decay
  rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal ((exp_twice _).trans_eq (by congr 1; ring))

namespace Based
variable (o : Based d X)
include o

theorem proj_cost (I) (g : X.volume ≤ exp r) (t : ℝ) :
    ocost (o.proj I) (t+r+2) ≤ ENNReal.ofReal (exp (-t)) := by
  rw [proj,sub_eq_add_neg, show t+r+2=t+1+r+1 by ring]
  refine (ocost_add _ _ (exp_twice (t+1+r))).trans ?_
  rw [ocost_neg]
  exact (add_le_add (splLow_cost _ g _) (splLow_cost _ g _)).trans (decay_twice t)

end Based

abbrev RB (R : Realization) := R.q.up.WR
abbrev RL (R : Realization) := R.B.up.RL
abbrev realize : G R ⟶ RB R := R.q.up.Wι
abbrev quotient : RL R U →+ RB R U := R.q.up.Rcls
abbrev liftR : L R U →+ RL R U := R.B.up.toRL
abbrev belongs (D : R.Rect) (w : RB R U) := (rGroup R D).part w
abbrev pullR (a : V ⟶ U) := R.B.up.Rpull a

theorem through.realize {x : G R U} (hx : through D x) :
    belongs D (realize x) := Wι_le _ _ hx

theorem belongs.mono {w : RB R U} (hw : belongs D w) (h : D ≤ E) :
    belongs E w := (spr R).mem h hw

theorem belongs.mul {v w : RL R U} (hv : belongs D (quotient v))
    (hw : belongs D (quotient w)) : belongs D (quotient (v*w)) := by
  unfold belongs quotient rGroup at *
  rw [RGroup_iff (R.q_le_field D)] at *
  exact (hv.and hw).mono fun _ h u t e => congrArg₂ (· * ·) (h.1 u t e) (h.2 u t e)

theorem res_quotient (a : V ⟶ U) (w) :
    (RB R).res a (quotient w) = quotient (pullR a w) :=
  R.q.up.res_Rcls ..

theorem realize_cls (x : L R U) :
    realize (cls x) = quotient (liftR x) := R.q.up.Wι_cls x

theorem through.lift {x : L R U} (hx : through D (cls x)) :
    belongs D (quotient (liftR x)) := realize_cls x ▸ hx.realize

theorem forget_incl (x : (R.V X).disc U) :
    forgetBox R X ((R.V X).incl x) = realize ((Z R X).arrow x) :=
  RAb.congr_apply (R.incl_archEmbed X) _

theorem realize_pr (I) {x : G R U} (hx : through (d.full D) x) :
    realize (pr d I x) = project (rGroup R) d I (realize x) :=
  (sp R).project_map I (spr R) (realize.appAdd U)
    (fun _ _ => through.realize) hx

namespace Based

variable (o : Based d X)
include o

theorem proj_nom (I) {x : G R U} (hx : through X x)
    {y : (R.V X).arch.obj U} (e : forgetBox R X y = realize x) :
    forgetBox R X ((o.proj I).hom y) = realize (pr d I x) := by
  rw [o.proj_app,e,realize_pr _ (show through (d.full X) x by rwa [o.full])]

theorem atFull {v : RB R U} (hv : belongs X v) :
    belongs (d.full X) v := by rwa [o.full]

variable {I : Arc} {x : L R U}
  (hx : through (d.high X I.r) (cls x))
include hx

theorem home : through X (cls x) :=
  hx.mono ((d.high_le X I.r_nonneg).trans_eq o.full)

theorem prod {w} (hw : belongs X (quotient w)) :
    belongs X (quotient (liftR x * w)) :=
  (o.home hx).lift.mul hw

abbrev out (_o : Based d X) (I : Arc) (x : L R U) (w : RL R U) : RB R U :=
  project (rGroup R) d I (quotient (liftR x * w))

theorem belongs_out {w} (hw : belongs X (quotient w)) :
    belongs X (o.out I x w) := by
  conv => lhs; rw [← o.full]
  exact (spr R).project_mem_full I (o.atFull (o.prod hx hw))

theorem out_add {v w} (hv : belongs X (quotient v)) (hw : belongs X (quotient w)) :
    o.out I x (v+w) = o.out I x v + o.out I x w := by
  rw [out,mul_add,map_add]
  exact (spr R).project_add I (o.atFull (o.prod hx hv)) (o.atFull (o.prod hx hw))

theorem out_eq {v w} (hv : belongs X (quotient v)) (e : quotient v = quotient w) :
    o.out I x v = o.out I x w := by
  have k (D) : belongs D (quotient (w-v)) := by
    rw [map_sub,e,sub_self]
    exact (rGroup R D).part.zero
  have h : o.out I x (w-v) = 0 :=
    (spr R).project_kill_high I (hx.lift.mul (k _))
  simpa [h] using (o.out_add hx hv (k _)).symm

theorem res_out {w} (hw : belongs X (quotient w)) (a : V ⟶ U) :
    (RB R).res a (o.out I x w) = o.out I (pull a x) (pullR a w) := by
  rw [out, ← (spr R).project_res I a (o.atFull (o.prod hx hw)),res_quotient]
  rfl

def chart : Chart U (rGroup R X) (rGroup R X) where
  graph a z t := belongs X z ∧
    ∃ w, quotient w = z ∧ t = o.out I (pull a x) w
  res := by
    rintro _ _ a _ _ ⟨hw,w,rfl,rfl⟩ b
    exact ⟨(rGroup R X).part.res _ hw,_,(res_quotient ..).symm,
      by rw [pull_comp,o.res_out (hx.pull a) hw]⟩
  uniq := by
    rintro _ a _ _ _ ⟨hw,_,rfl,rfl⟩ ⟨_,_,e,rfl⟩
    exact o.out_eq (hx.pull a) hw e.symm
  add := by
    rintro _ a _ _ _ _ ⟨hv,v,rfl,rfl⟩ ⟨hw,w,rfl,rfl⟩
    exact ⟨(rGroup R X).isGroup_part.add hv hw,v+w,map_add ..,
      (o.out_add (hx.pull a) hv hw).symm⟩
  src h := h.1
  tgt := by
    rintro _ a _ _ ⟨hw,_,rfl,rfl⟩
    exact o.belongs_out (hx.pull a) hw
  loc _ z hz := (R.q.up.loc_Rcls z).mono fun _ ⟨_,e⟩ =>
    ⟨_,(rGroup R X).part.res _ hz,_,e,rfl⟩

def op : SliceHom U (R.V X).arch.obj (R.V X).arch.obj :=
  (o.chart hx).hom

theorem app (a : V ⟶ U) {z w} (e : forgetBox R X z = quotient w) :
    forgetBox R X (o.op hx a z) = o.out I (pull a x) w := by
  have h := (o.chart hx).run_hom (a:=a)
    ⟨(rGroup R X).arrow_part z,w,e.symm,rfl⟩
  rw [run_arrow] at h
  exact h

theorem factor (a : V ⟶ U) {z w} (e : forgetBox R X z = quotient w) {v}
    (k : forgetBox R X v = quotient (liftR (pull a x) * w)) :
    o.op hx a z = (o.proj I).hom v := by
  rw [← RAb.app_eq_iff (forgetBox R X),o.app hx a e,o.proj_app,k]

omit o hx in
private theorem scale (r : ℝ) {v : (R.V X).arch.obj V} {w}
    (e : forgetBox R X v = quotient w) :
    forgetBox R X ((R.V X).arch.scalar r v) = quotient (r • w) := by
  have h : forgetBox R X ((R.V X).arch.scalar r v) = R.q.up.rsmul r (forgetBox R X v) :=
    RAb.congr_apply (R.V_scalar X r) v
  rw [h,e]
  exact R.q.up.rsmul_Rcls ..

theorem linear :
    ((R.V X).arch.over U).scalar.Inter ((R.V X).arch.over U).scalar (o.op hx) := by
  intro r
  refine SliceR.hom_ext _ _ (fun a z => ?_)
  change o.op hx a ((R.V X).arch.scalar r z) = (R.V X).arch.scalar r (o.op hx a z)
  refine (R.V X).arch.obj.sheaf.sep ((R.q.up.loc_Rcls (forgetBox R X z)).mono fun b ⟨w,e⟩ => ?_)
  rw [(forgetBox R X).natural] at e
  rw [(o.op hx).natural,((R.V X).arch.scalar r).natural,((R.V X).arch.scalar r).natural,
    (o.op hx).natural]
  have hw : belongs X (quotient w) := by
    rw [show quotient w = _ from e]
    exact (rGroup R X).arrow_part _
  obtain ⟨v,hv⟩ := ((rGroup R X).part_apply _).mp (o.prod (hx.pull (b ≫ a)) hw)
  have k := scale r hv
  rw [← mul_smul_comm] at k
  rw [o.factor hx _ (scale r e.symm) k,o.factor hx _ e.symm hv]
  exact RAb.congr_apply ((o.proj I).linear r) v

end Based

def SmallLabel (x : L R U) (s : ℝ) : Prop :=
  ∀ u, |(x u : ℝ)| ≤ s

theorem SmallLabel.res {x : L R U} {s} (hx : SmallLabel x s) (a : V ⟶ U) :
    SmallLabel (pull a x) s := fun _ => hx _

theorem small_exp (x : L R U) : ∃ s, SmallLabel x (exp s) := by
  obtain ⟨s,hs⟩ := (x.range_finite.image (fun n : ℤ => |(n:ℝ)|)).bddAbove
  exact ⟨s,fun u => (hs (Set.mem_image_of_mem _ (Set.mem_range_self u))).trans
    (by linarith [add_one_le_exp s])⟩

theorem ball {v : (R.V X).arch.obj V} {w} (e : forgetBox R X v = quotient w)
    {s} (hw : ∀ u, |w u| ≤ exp s) :
    (R.V X).arch.ball (exp (s+1)) v := by
  have he : (R.V X).arch.ball _ = _ := R.V_ball X (exp (s+1))
  rw [he]
  change R.q.up.Rball _ (forgetBox R X v)
  rw [e]
  let c := ContinuousMap.const (R.B.up.X V) (exp s)
  have hz : quotient (w+c) = quotient w := by
    rw [map_add, show quotient c = 0 from R.q.up.Rcls_const _, add_zero]
  rw [← hz]
  apply Rball_Rcls
  intro u
  change w u + exp s ∈ _
  obtain ⟨l,r⟩ := abs_le.mp (hw u)
  exact ⟨by linarith,(add_le_add_left r _).trans (exp_twice _)⟩

namespace Based
variable (o : Based d X) {I : Arc} {x : L R U}
  (hx : through (d.high X I.r) (cls x))

theorem cost (g : X.volume ≤ exp r) {s} (hs : SmallLabel x (exp s)) (t : ℝ) :
    BanSlice.raw ((R.V X).arch.over U) ((R.V X).arch.over U) (o.op hx) (s+t+r+3) ≤ decay t := by
  rw [BanSlice.raw_scaled_le_iff (o.linear hx) zero_lt_one, mul_one]
  intro V a z hz
  refine RAb.Part.cost_le_loc
    (((arch_ball_labels (R.q_le_field X) zero_le_one z).mp hz).mono
      fun b ⟨w,hw,small,e⟩ => ?_)
  rw [(rGroup R X).arrow.natural] at e
  obtain ⟨v,k⟩ := ((rGroup R X).part_apply _).mp
    (o.prod (hx.pull (b ≫ a)) (R.q.up.Rcls_mem hw))
  erw [(o.op hx).natural,o.factor hx _ e.symm k,show s+t+r+3 = (t+r+2)+(s+1) by ring,exp_add]
  have bv : (R.V X).arch.ball (exp (s+1)) v :=
    ball k (fun u => by
      change |↑(pull (b ≫ a) x u) * w u| ≤ _
      rw [abs_mul,abs_of_nonneg (small u).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (small u).2).trans (hs _))
  exact (Ban.cost_le_ocost_scaled (o.proj I) (t+r+2) (exp_pos _) bv).trans
    (o.proj_cost I g t)

open Filter in
theorem cont :
    BanSlice.Cont ((R.V X).arch.over U) ((R.V X).arch.over U) (o.op hx) := by
  obtain ⟨s,hs⟩ := small_exp x
  have h : Tendsto (fun t => exp (-(t-(s+X.volume)-3))) atTop (nhds 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_id))
  refine BanSlice.cont_of_le (g := fun t => decay (t-(s+X.volume)-3)) ?_ (fun t => ?_)
  · simpa [decay] using ENNReal.tendsto_ofReal h
  · simpa only [show s+(t-(s+X.volume)-3)+X.volume+3=t by ring] using o.cost hx (r:=X.volume)
      (by linarith [add_one_le_exp X.volume]) hs (t-(s+X.volume)-3)

def S : RealMove R U X X :=
  ⟨o.op hx, o.linear hx, o.cont hx⟩

def H (c : Contact) (x : L R U) : RealMove R U X X := by
  classical
  exact if h : through (d.arc X c.mult) (cls x)
    then (o.proj c.input).over U ≫ o.S (Scene.separated h)
    else 0

variable {c : Contact}

theorem cost_H (h : through (d.arc X c.mult) (cls x))
    (g : X.volume ≤ exp r) {s} (hs : SmallLabel x (exp s)) (t : ℝ) :
    ocost (o.H c x) (s+2*(t+r)+7) ≤ decay t := by
  rw [H,_root_.dite_eq_left h,show s+2*(t+r)+7 = (t+1+r+2)+(s+(t+1)+r+3) by ring]
  refine (ocost_comp ..).trans ?_
  rw [Ban.ocost_over]
  exact (add_le_add (o.proj_cost c.input g _) (o.cost _ g hs _)).trans (decay_twice t)

end Based

namespace Lens
variable (l : Lens R X)

theorem based : Based l.d X := l.here

def pair : Contact := .strictPair l.pos l.lt l.lt_one

theorem cut_iff {z z' : RB R V} (hz : belongs X z) :
    l.Cut z z' ↔ project (rGroup R) l.d l.pair.output z = z' := by
  have p := l.pos.le
  have u := (l.lt.trans l.lt_one).le
  have hp := l.based.atFull hz
  change _ ↔ project (rGroup R) l.d (.low l.pos u) z = z'
  rw [(spr R).project_low _ _ hp]
  constructor
  · rintro ⟨h,k⟩; exact (spr R).lowCut_eq (D:=X) p u h k
  · rintro rfl; exact (spr R).lowCut_spec p u hp

namespace Tint

variable {l} (m : l.Tint U)

theorem high_u : through (l.d.high X l.u) (cls m.x) :=
  (through_cls m.x).mpr m.read

theorem high_v : through (l.d.high X l.pair.output.r) (cls m.x) :=
  m.high_u.mono l.inlet_le

def formula := l.based.S (I := l.pair.output) m.high_v

theorem prod_eq (a : V ⟶ U) (w) :
    m.product a w = quotient (liftR (pull a m.x) * w) := rfl

theorem represents_formula : m.Represents m.formula := by
  intro V a w z e z'
  change _ ↔ forgetBox R X (l.based.op (I:=l.pair.output) m.high_v a z) = z'
  have hw : belongs X (quotient w) := e ▸ (rGroup R X).arrow_part z
  rw [m.prod_eq,l.based.app (I:=l.pair.output) m.high_v a e]
  exact l.cut_iff (l.based.prod (I:=l.pair.output) (m.high_v.pull a) hw)

end Tint
end Lens
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Mask
