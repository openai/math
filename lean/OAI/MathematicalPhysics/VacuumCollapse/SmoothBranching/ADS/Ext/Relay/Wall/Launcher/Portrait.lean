module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorRGeometryWallLauncherPiston
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.LauncherContract

/-!
# Comparing wall launches

Crank data including crank labels use an intrinsic frame. Accordingly
the constructions are unchanged by time and longitude shifts
(and reversal), provided the metric follows along.
The longitude shift can include going around the circle and
comparing two lifts of a ruling.

Here we work out such comparisons under a metric agreement
*through germs* at prefixes. For the launch part we need it only
at the launch point.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Geod DSL Ops
open scoped Matrix
local notation "bil" => Geod.bil
open ZoomCalc.Cart Ext.Round Geod.Round Filter
open AxK (srad sdir dr)
open scoped Grease

variable [Zoom]

/-! ## Rotation laws -/

section
variable (a b : K) (v w : Vec K)

theorem yaw_add : yaw a (v+w) = yaw a v + yaw a w := by
  funext j; fin_cases j <;> simp [yaw] <;> ring

theorem yaw_sub : yaw a (v-w) = yaw a v - yaw a w := by
  funext j; fin_cases j <;> simp [yaw] <;> ring

theorem yaw_smul : yaw a (b • v) = b • yaw a v := by
  funext j; fin_cases j <;> simp [yaw] <;> ring

theorem yaw_zero : yaw a 0 = 0 := by
  funext j; fin_cases j <;> simp [yaw]

theorem yaw_yaw : yaw a (yaw b v) = yaw (a+b) v := by
  simp only [yaw,K.cos_add,K.sin_add,Matrix.cons_val]
  congr 1
  · ring
  congr 1
  ring

theorem yaw_dot : yaw a v ⬝ᵥ yaw a w = v ⬝ᵥ w := by
  simp only [dotProduct,Fin.sum_univ_three,yaw,Matrix.cons_val]
  linear_combination (v 0 * w 0 + v 1 * w 1) * (K.sin_sq_add_cos_sq a)

theorem sway_sway (s t) (x : State K) :
    sway s a (sway t b x) = sway (s+t) (a+b) x :=
  Prod.ext ((add_assoc x.1 t s).trans (by rw [add_comm t]; rfl)) (Prod.ext (yaw_yaw ..) rfl)

end

section
variable (w : Copy) (a φ b t : K)

private theorem cos_rotate : cos (φ+a) = cos a * cos φ - sin a * sin φ := by
  rw [add_comm]; exact K.cos_add ..

private theorem sin_rotate : sin (φ+a) = sin a * cos φ + cos a * sin φ := by
  rw [add_comm]; exact K.sin_add ..

private theorem yawr (v : Vec K) : yaw a v =
    ![cos a * v 0 - sin a * v 1, sin a * v 0 + cos a * v 1, v 2] := rfl

theorem yaw_polar : yaw a (polar φ b) = polar (φ+a) b := by
  rw [yawr]
  simp only [polar,cos_rotate,sin_rotate,Matrix.cons_val]
  congr 1
  · ring
  congr 1
  ring

theorem yaw_east : yaw a (east φ) = east (φ+a) := by
  rw [yawr]
  simp only [east,cos_rotate,sin_rotate,Matrix.cons_val]
  congr 1
  · ring
  congr 1
  ring

theorem yaw_south : yaw a (south φ b) = south (φ+a) b := by
  rw [yawr]
  simp only [south,cos_rotate,sin_rotate,Matrix.cons_val]
  congr 1
  · ring
  congr 1
  ring

theorem yaw_unit : yaw a (unit w φ b t) = unit w (φ+a) b t := by
  rw [unit,yaw_sub,yaw_smul,yaw_smul,yaw_polar,yaw_east]; rfl

theorem yaw_unitDot : yaw a (unitDot w φ b t) = unitDot w (φ+a) b t := by
  rw [unitDot,yaw_sub,yaw_smul,yaw_smul,yaw_polar,yaw_east]; rfl

end

theorem slide_eq (t a z) : slide t a z = Rig.move a t z := by
  ext
  · rename_i i
    fin_cases i <;> simp [slide,axis,Rig.move] <;> rfl
  · simp [slide,axis,Rig.move]

theorem slide_band {p t a z} : slide t a z ∈ band p ↔ z ∈ band p := by
  rw [slide_eq]
  simp only [band, Set.mem_ofPred_eq, Rig.move_colat]
  rfl

theorem orbit_slide (p w t a z) :
    orbit p w (slide t a z) = sway t a (orbit p w z) := by
  rw [slide_eq]
  dsimp only [orbit,sway]
  rw [Rig.move_date,Rig.move_az,Rig.move_colat,yaw_unit,add_right_comm _ t]
  rfl

section
variable {e j : Bool} {i : Rotate.Iso} {t a : K} (h : Sighting e j i t a)
include h

theorem sight_pos (b : K) (v : Vec K) :
    i.pos (flip e (Matrix.vecCons b v)) = flip j (Matrix.vecCons (b+t) (yaw a v)) := by
  have m := h 1 (b,v,-2)
  dsimp only [sway,cart] at m
  rw [show (3:K) + 1 * -2 = 1 by norm_num, one_smul,one_smul] at m
  exact m

theorem sight_m (b : K) (v : Vec K) :
    i.m *ᵥ flip e (Matrix.vecCons b v) = flip j (Matrix.vecCons b (yaw a v)) := by
  have m := sight_pos h 0 0
  have z : flip e (Matrix.vecCons (0:K) 0) = 0 := by
    cases e <;> funext k <;> fin_cases k <;> simp [flip]
  rw [z,Rotate.Iso.pos,Matrix.mulVec_zero,zero_add,zero_add,yaw_zero] at m
  apply add_right_cancel (b:=i.a)
  change i.pos _ = _
  rw [sight_pos h,m,←flip_add]
  congr 1
  funext k; cases k using Fin.cases <;> simp

end

/-! ## Comparing molds -/

structure Pose (f g : Mold K) (i : Rotate.Iso) (t a : K) : Prop where
  copy : g.r.copy = f.r.copy
  p : g.r.p = f.r.p
  spin : g.r.s = f.r.s
  pitch : g.r.ℓ = f.r.ℓ
  spin_ne : f.r.s ≠ 0
  zoom : f.d = Dials.zoom
  zoom' : g.d = Dials.zoom
  sight : Sighting f.r.south g.r.south i t a

/-- Normalized shift underlying the label step. -/
def Mold.toss (f : Mold K) (t a : K) := f.input ![a,0,t]

def motion (i : Rotate.Iso) : Motion := ⟨i.m,i.a⟩

def fitting (f g : Mold K) (i : Rotate.Iso) (x : Pt K) : Prop :=
  g.g (i.pos x) = i.m * f.g x * i.mᵀ

def agrees (f g : Mold K) (i : Rotate.Iso) (x : Pt K) : Prop :=
  ∀ᶠ y in nhdsZ x, fitting f g i y

structure ReadyLaunch (f : Mold K) (x : Vec K) : Prop where
  q : HolAt f.q x
  lead : HolAt f.lead x
  χ : HolAt f.χ x
  g : HolAt f.g (f.q x)

section

variable {f g : Mold K} {i : Rotate.Iso} {t a : K}

theorem agrees.fits {x} (h : agrees f g i x) : fitting f g i x :=
  of_eventually_nhdsZ h

theorem toss_one (x : Vec K) : (x + f.toss t a) 1 = x 1 := add_zero _

namespace Pose
variable (c : Pose f g i t a)
include c
local notation "Δ" => f.toss t a
local notation "E" => f.r.step a t

theorem start : g.r.start = f.r.start := by
  funext b; simp only [Rig.start,c.p,c.copy]

theorem aperture : g.aperture = f.aperture := by
  funext b; simp only [Mold.aperture,Mold.skew,c.pitch,c.copy]

theorem pack : g.r.pack = f.r.pack := by
  funext b; simp only [Rig.pack,Rig.form,c.pitch,c.copy,c.spin]

theorem tick : g.r.tick = f.r.tick := by
  funext b u; simp only [Rig.tick,c.start,Rig.pace,c.pitch,c.p]

theorem encode (b) :
    g.r.encode (slide t a b) = f.r.encode b + (E,0) := by
  rw [slide_eq,Rig.encode,c.pack,c.tick]
  simpa only [Prod.mk_add_mk,add_zero,Rig.encode] using f.r.encode_move a t b

theorem hoisted (x) : g.hoisted (x+Δ) = slide t a (f.hoisted x) := by
  have d (u v) : f.aperture (u+v) = f.aperture u + f.aperture v := by
    funext k; fin_cases k
    · rfl
    · rfl
    · simp [Mold.aperture]; ring
  rw [Mold.hoisted,c.aperture,toss_one,c.start,d,Mold.toss,f.aperture_input,slide_eq]
  rfl

theorem q (x) : g.q (x+Δ) = i.pos (f.q x) := by
  rw [Mold.q,c.p,c.spin,c.copy,c.hoisted]
  dsimp only [predict]
  rw [orbit_slide]
  exact (c.sight f.r.s (orbit _ _ _)).symm

theorem radius (x) : g.radius (x+Δ) = f.radius x := by
  simp only [Mold.radius,toss_one,c.start,c.spin,c.p,c.copy]

theorem axes (x) : g.axes (x+Δ) = i.m * f.axes x := by
  apply Matrix.mulVec_injective; funext w
  rw [←Matrix.mulVec_mulVec,g.axes_apply,f.axes_apply]
  dsimp only
  rw [sight_m c.sight,toss_one,c.start,c.radius,c.copy,
    yaw_add,yaw_smul,yaw_smul,yaw_add,yaw_smul,yaw_smul,
    yaw_unit,yaw_south,yaw_unitDot]
  rfl

theorem atLabel (l) : g.atLabel (l+E) = f.atLabel l + Δ := by
  unfold Mold.atLabel
  rw [c.spin,Pi.add_apply,Pi.add_apply,Pi.add_apply,f.r.step_colat,add_zero]
  have v : Δ = ![a,0,f.r.form ![a,0,t]] := rfl
  have d : g.clamp (l 1) = f.clamp (l 1) := by simp only [Mold.clamp,c.p]
  rw [v,d,add_div,show E 2 / f.r.s = _ from
    mul_div_cancel_left₀ (f.r.form ![a,0,t]) c.spin_ne, f.r.step_az]
  simp

theorem C : g.C = f.C := by simp only [Mold.C,c.copy,c.p]

theorem y : g.y = f.y := by
  funext b; simp only [Mold.y,Mold.skew,c.copy,c.start,c.pitch]

theorem v : g.v = f.v := by
  funext b; simp only [Mold.v,c.copy,c.p,c.start]

theorem z : g.z = f.z := by
  funext b
  simp only [Mold.z,Mold.radialSlope,Mold.h,c.start,c.copy,c.spin,c.p,c.v,c.zoom,c.zoom']

omit c in
theorem unspin (i : Rotate.Iso) (m : Mat4 K) :
    i.mᵀ * (i.m*m*i.mᵀ) * i.m = m := by
  rw [←mul_assoc,←mul_assoc,i.orth,one_mul,mul_assoc,i.orth,mul_one]

section
variable {x : Vec K} (h : fitting f g i (f.q x))
include h

theorem crank : g.crank (x+Δ) = f.crank x := by
  rw [Mold.crank,toss_one,c.axes,c.q,h,c.y,c.z,c.v,c.spin,c.C,Matrix.transpose_mul,
    mul_assoc _ i.mᵀ, mul_assoc, ←mul_assoc (_ * _),unspin, ←mul_assoc]
  rfl

theorem lead : g.lead (x+Δ) = i.m *ᵥ f.lead x := by
  rw [Mold.lead,c.axes,c.crank h,←Matrix.mulVec_mulVec]; rfl

theorem column : g.column (x+Δ) = i.m *ᵥ f.column x := by
  rw [Mold.column,c.axes,c.crank h,←Matrix.mulVec_mulVec]; rfl

theorem χ : g.χ (x+Δ) = f.χ x := by rw [Mold.χ,c.crank h]; rfl

end

theorem guide_q (l) : g.guide.q (l+E) = i.pos (f.guide.q l) := by
  change g.q _ = _
  rw [c.atLabel,c.q]; rfl

theorem guide_lead {l} (h : fitting f g i (f.guide.q l)) :
    g.guide.lead (l+E) = i.m *ᵥ f.guide.lead l := by
  change g.lead _ = _
  rw [c.atLabel]
  exact c.lead h

theorem guide_j {l} (h : fitting f g i (f.guide.q l)) :
    g.guide.j (l+E) = f.guide.j l := by
  change g.restricted _ = _
  rw [Mold.restricted,c.atLabel,c.χ (x:=f.atLabel l) h,c.spin,c.C]
  rfl

/-! ## Fringe, including focus tuning -/

omit c in
theorem bil_spin (i : Rotate.Iso) (m : Mat4 K) (x y) :
    bil (i.m*m*i.mᵀ) (i.m *ᵥ x) (i.m *ᵥ y) = bil m x y := by
  rw [bil_change,unspin]

section
variable [ArcTheory] {x : Vec K} (h : agrees f g i (f.q x))
  (r : ReadyLaunch f x) (s : ReadyLaunch g (x + f.toss t a))

omit c in
theorem dspin {q} (hg : agrees f g i q)
    (m : HolAt f.g q) (n : HolAt g.g (i.pos q)) (v) :
    difZ g.g (i.pos q) (i.m *ᵥ v) = i.m * difZ f.g q v * i.mᵀ := by
  have k : HasDifZ i.pos q v (i.m *ᵥ v) :=
    (((HasDifZ.const i.m).mulVecZ .id).add (.const i.a)).congr_value (by simp)
  rw [←((k.comp n).congr hg).difZ]
  exact ((((HasDifZ.const i.m).matMulZ (m.hasDifZ v)).matMulZ
    (.const i.mᵀ)).congr_value (by simp)).difZ

omit c [ArcTheory] in
theorem dshift (D v) : HasDifZ (fun y => y + D) x v v :=
  (HasDifZ.id.add (.const D)).congr_value (add_zero _)

include h r s

theorem dlead (v) : difZ g.lead (x+Δ) v = i.m *ᵥ difZ f.lead x v := by
  have e : ∀ᶠ y in nhdsZ x, g.lead (y+Δ) = i.m *ᵥ f.lead y :=
    (r.q.contAtZ.tendsto.eventually h).mono fun _ => c.lead
  exact (((dshift (x:=x) Δ v).comp s.lead).congr e).difZ.symm.trans <|
    (((HasDifZ.const i.m).mulVecZ (r.lead.hasDifZ v)).congr_value (by simp)).difZ

theorem dχ (v) : difZ g.χ (x+Δ) v = difZ f.χ x v :=
  (((dshift (x:=x) Δ v).comp s.χ).congr
    ((r.q.contAtZ.tendsto.eventually h).mono fun _ => c.χ)).difZ.symm

theorem excess : g.excess (x+Δ) = f.excess x := by
  have k : HolAt g.g (i.pos (f.q x)) := c.q x ▸ s.g
  dsimp only [Mold.excess,Mold.desired]
  simp only [c.zoom,c.zoom',Dials.zoom,c.q]
  rw [c.column h.fits,c.lead h.fits,c.crank h.fits,h.fits,dspin h r.g k,c.dlead h r s]
  simp only [bil_spin]

theorem focus (e : g.r.k = f.r.k) : g.focus (x+Δ) = f.focus x := by
  rw [Mold.focus,Mold.focus,e,c.excess h r s,c.crank h.fits,c.zoom,c.zoom']
  simp only [Dials.zoom,c.dχ h r s]

end

theorem base (l) : g.fringe.base (l+E) = f.fringe.base l + f.C * a := by
  change g.C * (l 0 + a) = _
  rw [c.C,mul_add]; rfl

section
variable (e : g.r.k = f.r.k)
include e

theorem tile (l) : g.fringe.tile (l+E) = f.fringe.tile l + f.fringe.tile E := by
  change g.r.k * ((l 2 + E 2) / _) = _
  rw [e,c.spin,add_div,mul_add]; rfl

theorem tilt {l} (h : fitting f g i (f.guide.q l)) :
    g.fringe.tilt (l+E) = f.fringe.tilt l := by
  change g.χ _ / _ = _
  rw [c.atLabel,c.χ (x:=f.atLabel l) h,e]; rfl

theorem bias {l} (h : fitting f g i (f.guide.q l)) :
    g.fringe.bias (l+E) = f.fringe.bias l := by
  dsimp only [Mold.fringe]
  rw [c.atLabel,c.crank (x:=f.atLabel l) h,e]

variable [ArcTheory] (rf : ∀ l, ReadyLaunch f (f.atLabel l))
  (rg : ∀ l, ReadyLaunch g (g.atLabel l))
include rf rg

theorem fringe_focus {l} (h : agrees f g i (f.guide.q l)) :
    g.fringe.focus (l+E) = f.fringe.focus l := by
  change g.focus _ = _
  rw [c.atLabel]
  exact c.focus h (rf l) (c.atLabel l ▸ rg _) e

theorem fringe (fit : ∀ y, fitting f g i y) (l) :
    f.fringe.Match g.fringe l E := by
  refine ⟨0,fun v _ => ?_⟩
  rw [Fringe.probe,Fringe.probe,c.tile e,c.tile e,c.base,c.base,c.tilt e (fit _),c.bias e (fit _),
    c.fringe_focus e rf rg (.of_forall fit), add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]

end

/-! ## Through to the course -/

omit c in
theorem price_m (i : Rotate.Iso) : Price 0 i.m := by
  intro j k
  refine Price.one.of_abs_le (sq_le_sq.mp ?_)
  rw [one_pow,←Matrix.one_apply_eq k (α:=K),←i.orth,Matrix.mul_apply,sq]
  exact Finset.single_le_sum (f:=fun u => i.m u k * i.m u k)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)

theorem match_guide [ArcTheory] {b : Coord K} {p : ℝ} {w}
    (r : f.guide.Ready p w b)
    (fit : ∀ u ∈ Set.Icc 0 1, agrees f g i (f.guide.Z (b.1,b.2*u))) :
    (motion i).Match p f.guide g.guide b E where
  det := by
    have m := congrArg Matrix.det i.orth
    rw [Matrix.det_mul,Matrix.det_one] at m
    exact right_ne_zero_of_mul (m ▸ one_ne_zero)
  price := (price_m i).mono (neg_nonpos.mpr r.safe.nonneg)
  launch := by
    have h : HolAt f.guide.q b.1 := by
      simpa only [Guide.probe,sub_add_cancel] using
        r.wide.holAt.fst.add (.const (f.guide.q b.1))
    have e := fit 0 ⟨le_rfl,zero_le_one⟩
    rw [Guide.Z,mul_zero,at_zero] at e
    obtain ⟨v,k⟩ := h.contAtZ.tendsto.eventually e
    exact ⟨v, fun l hl => ⟨c.guide_q l,c.guide_lead (k hl),c.guide_j (k hl)⟩⟩
  metric u hu := by
    obtain ⟨v,k⟩ := fit u hu
    refine ⟨v,fun x hx => ?_⟩
    change _ = _ * g.g (i.pos x) * _
    rw [k hx]; exact (unspin ..).symm

theorem observe (x : Pt K) :
    g.observe (i.pos x) = sway t a (f.observe x) := by
  have e : flip f.r.south (Matrix.vecCons (f.β * x 0) (tail f.r.south (ksp x))) = x :=
    point_ext (by rw [flip_date]; exact f.double _) (by rw [flip_space,sp_cons,tail_tail])
  have m := sight_pos c.sight (f.β * x 0) (tail f.r.south (ksp x))
  rw [e] at m
  have h : srad (i.pos x) = srad x := by
    rw [srad,m,flip_space,sp_cons,tail_dot,yaw_dot,tail_dot]; rfl
  dsimp only [sway,Mold.observe,sdir,Round.R]
  rw [c.spin,h,m,flip_date,flip_space,sp_cons,tail_smul,tail_smul f.r.south,tail_tail,yaw_smul]
  exact Prod.ext (g.double _) rfl

end Pose
end

/-! ## The working band -/

/-- The band with a little extra, within the unclamped region. -/
def field (p : K) : Set (Param K) :=
  {z | z.1 1 ∈ Set.Ioo (0.046*p) (1.154*p) ∧ |z.2| < 1.17}

/-- Readiness through the band. -/
structure Printed (f : Mold K) (fee : ℝ) : Prop where
  rig : f.r.OK
  zoom : f.d = Dials.zoom
  launch (l) : ReadyLaunch f (f.atLabel l)
  lit {b} : b ∈ field f.r.p → f.Lit (f.r.encode b).1 (f.label b)
  stamp {b} : b ∈ field f.r.p → f.Passport b
  encode {b} : b ∈ field f.r.p → HolAt f.r.encode b
  safe {b} : b ∈ field f.r.p → ∃ w, f.guide.Ready fee w (f.r.encode b)

theorem room_abs {d : K} (x : K) (h : 0 < d) : ∀ᶠ y in nhdsZ x, |y - x| < d := by
  obtain ⟨r,a⟩ := exists_low h.ne'
  exact (eventually_high_nhdsZ r).mono fun _ b =>
    (b.abs_lt a).trans_eq (abs_of_pos h)

theorem room {l u x : K} (h : x ∈ Set.Ioo l u) : ∀ᶠ y in nhdsZ x, y ∈ Set.Ioo l u :=
  ((room_abs x (sub_pos.mpr h.1)).and (room_abs x (sub_pos.mpr h.2))).mono
    fun _ m => ⟨by linarith only [(abs_lt.mp m.1).1], by linarith only [(abs_lt.mp m.2).2]⟩

theorem field_open [ArcTheory] {p b} (h : b ∈ field p) :
    ∀ᶠ y in nhdsZ b, y ∈ field p := by
  have i := HolAt.id (x:=b)
  exact ((i.fst.apply 1).contAtZ.tendsto.eventually (room h.1)).and
    (i.snd.contAtZ.tendsto.eventually ((room (abs_lt.mp h.2)).mono fun _ => abs_lt.mpr))

theorem band_field {p} (h : (0:K) < p) : band p ⊆ field p :=
  fun _ m => ⟨⟨by linarith only [h,m.1.1],by linarith only [h,m.1.2]⟩, m.2.trans_lt (by norm_num)⟩

theorem sheet_field {p} (h : (0:K) < p) : Course.sheet p ⊆ field p :=
  fun _ m => ⟨⟨by linarith only [h,m.1.1],by linarith only [h,m.1.2]⟩, m.2.trans_lt (by norm_num)⟩

theorem slide_field {p b t a} : slide t a b ∈ field p ↔ b ∈ field p := by
  rw [slide_eq]
  simp only [field,Set.mem_ofPred_eq,Rig.move_colat]; rfl

def back (f : Mold K) (b : Param K) : Set (Param K) :=
  {y | y.1 = b.1 ∧ y.2 ∈ Set.uIcc (f.r.start (b.1 1)) b.2}

section
variable {f : Mold K} {b : Param K}

theorem field_back (r : f.r.OK) (h : b ∈ field f.r.p) : back f b ⊆ field f.r.p := by
  rintro y ⟨e,m⟩
  refine ⟨e.symm ▸ h.1, abs_lt.mpr ⟨lt_of_lt_of_le ?_ m.1,m.2.trans_lt ?_⟩⟩
  · exact lt_min ((show -(1.17:K) < -0.5 by norm_num).trans_le (abs_le.mp (r.start_abs _)).1)
      (abs_lt.mp h.2).1
  · exact max_lt ((abs_le.mp (r.start_abs _)).2.trans_lt (by norm_num)) (abs_lt.mp h.2).2

theorem parse_back {s} (m : s ∈ Set.uIcc 0 (f.r.encode b).2) :
    ∃ y ∈ back f b, f.r.encode y = ((f.r.encode b).1,s) := by
  have e := (f.r.time_mono (b.1 1)).monotone.mapsTo_uIcc m
  rw [Rig.encode, f.r.time_tick] at e
  rw [show f.r.time (b.1 1) 0 = f.r.start (b.1 1) by simp [Rig.time]] at e
  exact ⟨(b.1,f.r.time (b.1 1) s),⟨rfl, e⟩, Prod.ext rfl (f.r.tick_time ..)⟩

theorem partway (x : K) {u} (hu : u ∈ Set.Icc (0:K) 1) :
    x*u ∈ Set.uIcc 0 x := by
  rcases le_total 0 x with h|h
  · rw [Set.uIcc_of_le h]; exact ⟨mul_nonneg h hu.1,mul_le_of_le_one_right h hu.2⟩
  · rw [Set.uIcc_of_ge h]
    exact ⟨(mul_one x).symm.trans_le (mul_le_mul_of_nonpos_left hu.2 h),
      mul_nonpos_of_nonpos_of_nonneg h hu.1⟩

namespace Printed
variable {d : ℝ} (r : Printed f d) (h : b ∈ field f.r.p)
include r h

theorem match_place : f.guide.Z (f.r.encode b) = f.place b :=
  (r.stamp h).match_place (r.lit h)

theorem portrait : f.course b = f.observe (f.guide.Z (f.r.encode b)) := by
  rw [r.match_place h,(r.stamp h).at_place]; rfl

theorem prefixes {P : Pt K → Prop} (fit : ∀ y ∈ back f b, P (f.place y))
    {s} (m : s ∈ Set.uIcc 0 (f.r.encode b).2) :
    P (f.guide.Z ((f.r.encode b).1,s)) := by
  obtain ⟨y,l,e⟩ := parse_back m
  rw [←e,r.match_place (field_back r.rig h l)]
  exact fit y l

theorem at_launch {P : Pt K → Prop} (fit : ∀ y ∈ back f b, P (f.place y)) :
    P (f.guide.q (f.r.encode b).1) := by
  rw [←at_zero]
  exact r.prefixes h fit Set.left_mem_uIcc

end Printed
end

namespace Pose
variable [ArcTheory] [MatchAPI] {f g : Mold K} {i : Rotate.Iso} {t a : K}
  (c : Pose f g i t a) {d : ℝ} (r : Printed f d) (s : Printed g d)
  {b : Param K} (h : b ∈ field f.r.p)
  (fit : ∀ y ∈ back f b, agrees f g i (f.place y))
include c r s h fit

theorem track :
    ∀ᶠ u in nhdsZ (f.r.encode b), g.guide.Z (u + (f.r.step a t,0)) = i.pos (f.guide.Z u) := by
  obtain ⟨_,rf⟩ := r.safe h
  have k : slide t a b ∈ field g.r.p := by rwa [slide_field,c.p]
  obtain ⟨_,sg⟩ := s.safe k
  rw [c.encode] at sg
  have m := c.match_guide rf fun _ hu => r.prefixes h fit (partway _ hu)
  exact ⟨_,fun u hu => congrArg Prod.fst (m.ride rf sg u hu)⟩

theorem follow :
    ∀ᶠ y in nhdsZ b, g.course (slide t a y) = sway t a (f.course y) := by
  refine ((field_open h).and
    ((r.encode h).contAtZ.tendsto.eventually (c.track r s h fit))).mono ?_
  rintro y ⟨l,m⟩
  have k : slide t a y ∈ field g.r.p := by rwa [slide_field,c.p]
  rw [s.portrait k,r.portrait l,c.encode,m,c.observe]

theorem heading (e : i = .ident) :
    g.guide.heading (g.r.encode (slide t a b)) = f.guide.heading (f.r.encode b) := by
  rw [c.encode]
  apply difZ_congr_line
  refine ((limZ_line (f.r.encode b) (0,1)).tendsto.eventually (c.track r s h fit)).mono ?_
  intro u m
  rw [add_right_comm,m,e,Rotate.Iso.pos_ident]

end Pose

/-! ## Deck transformations -/

theorem deck_sway {k} (h : IntK k) (x : State K) : sway 0 (k*(2*K.pi)) x = x := by
  have e : KC.phase (k*(2*K.pi)) = 1 := by rw [mul_comm]; exact KC.wave_eq_one_iff.mpr h
  refine Prod.ext (add_zero _) (Prod.ext ?_ rfl)
  change yaw _ _ = _
  rw [yaw,←KC.phase_re,←KC.phase_im,e]
  funext j; fin_cases j <;> simp

theorem fitting_ident {f g : Mold K} {x} (e : f.g x = g.g x) :
    fitting f g .ident x := by simp [fitting,e]

theorem agrees_ident {f g : Mold K} {x} (e : f.g =ᶠ[nhdsZ x] g.g) :
    agrees f g .ident x := e.mono fun _ => fitting_ident

namespace Printed
variable {f : Mold K} {d : ℝ} (r : Printed f d)
include r

theorem pose {k} (h : IntK k) : Pose f f .ident 0 (k*(2*K.pi)) :=
  ⟨rfl,rfl,rfl,rfl,r.rig.s_pos.ne',r.zoom,r.zoom,fun _ _ => by rw [deck_sway h,Rotate.Iso.pos_ident]⟩

theorem periodic [ArcTheory] [MatchAPI] {b z} (h : b ∈ field f.r.p) (e : decked b z) :
    f.course z = f.course b := by
  obtain ⟨k,m,rfl⟩ := e
  have g := of_eventually_nhdsZ ((r.pose m).follow r r h (fun _ _ => agrees_ident .rfl))
  rwa [slide_eq,Rig.move_shift,deck_sway m] at g

theorem aligned [ArcTheory] [MatchAPI] {b z} (h : b ∈ field f.r.p) (e : decked b z) :
    f.guide.heading (f.r.encode z) = f.guide.heading (f.r.encode b) := by
  obtain ⟨k,m,rfl⟩ := e
  rw [←Rig.move_shift,←slide_eq]
  exact (r.pose m).heading r r h (fun _ _ => agrees_ident .rfl) rfl

theorem height {b} (h : b ∈ field f.r.p) :
    0 < f.β * (f.place b) 3 := by
  rw [(r.stamp h).at_place]
  exact lt_of_lt_of_le (by norm_num) (r.stamp h).height

theorem side {g d' b z} (s : Printed g d') (h : b ∈ field f.r.p) (k : z ∈ field g.r.p)
    (e : f.place b = g.place z) : f.r.south = g.r.south := by
  have m := r.height h
  have n := s.height k
  rw [e,Mold.β] at m
  rw [Mold.β] at n
  revert m n
  cases f.r.south <;> cases g.r.south <;> simp <;> intros <;> linarith

end Printed

/-! ## Small symmetry errors from small finite variations

Working with finite variations simplifies perturbation
through the geodesic comparison (including through labels).
-/

section
variable [GenericTheory]
  {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem size_swap (x y : A) : size (x-y) = size (y-x) := by
  rw [←neg_sub y x,size_neg]

theorem closed_bound {f : K → A} {x : A} (h : LimZ (puncturedZ 0) f x) {b}
    (k : ∀ᶠ t in puncturedZ 0, size (f t) ≤ b) : size x ≤ b := by
  by_contra! n
  obtain ⟨p,l⟩ := exists_low (sub_pos.mpr n).ne'
  obtain ⟨t,a,d⟩ := (k.and (h.high p)).exists
  have u := (high_size.mpr d).abs_lt l
  rw [abs_of_pos (sub_pos.mpr n), abs_of_nonneg (size_nonneg _),size_swap] at u
  have v := size_add_le (x-f t) (f t)
  rw [sub_add_cancel] at v
  linarith only [u,v,a]

theorem slope_bound {f : K → A} {x} (h : HasDifZ f 0 1 x) {b}
    (k : ∀ᶠ t in nhdsZ 0, size (f 0 - f t) ≤ b * |t|) : size x ≤ b := by
  refine closed_bound h.limZ ?_
  filter_upwards [eventually_ne_puncturedZ, k.filter_mono puncturedZ_le] with t ht m
  rw [smul_eq_mul,mul_one,zero_add,size_smul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr ht),
    size_swap,mul_comm]
  exact m
end

/-- Course difference bound, at one point. -/
structure Gauge (z : Param K) (c d : Course K) (b : K) : Prop where
  pos : size (c z - d z) ≤ b
  var (v) : size v ≤ 1 → size (difZ c z v - difZ d z v) ≤ b

theorem Gauge.congr {z c d e b} (h : Gauge z c d b) (k : d =ᶠ[nhdsZ z] e) :
    Gauge z c e b where
  pos := (eq_of_eventuallyEq_nhdsZ k) ▸ h.pos
  var v hv := (difZ_congr k v) ▸ h.var v hv

structure Toll (z : Param K) (c : Course K) (b : K) : Prop where
  pos : size (c z) ≤ b
  var (v) : size v ≤ 1 → size (difZ c z v) ≤ b

section
variable [ArcTheory] {F : K → Course K} {z : Param K}
    (h : HolAt (Function.uncurry F) (0,z)) {e : Course K}
    (k : ∀ᶠ y in nhdsZ z, HasDifZ (fun t => F t y) 0 1 (e y))
include h k

theorem mixed_rate (v : Param K) :
    HasDifZ (fun t => difZ (F t) z v) 0 1 (difZ e z v) := by
  let G := Function.uncurry F
  have s t : difZ (F t) z v = difZ G (t,z) (0,v) := by
    refine difZ_congr_line (.of_forall fun u => ?_)
    simp [G]
  have a y : difZ (fun t => F t y) 0 1 = difZ G (0,y) (1,0) := by
    refine difZ_congr_line (.of_forall fun u => ?_)
    simp [G]
  change HolAt G _ at h
  have b := (h.holAt_difZ_const (1,0)).hasDifZ_comp (f:=fun y=>(0,y)) (v:=v)
    ((HasDifZ.const 0).pair .id)
  rw [(b.congr (k.mono fun y m => (a y).symm.trans m.difZ)).difZ,h.difZ_comm]
  simp only [s]
  exact (h.holAt_difZ_const (0,v)).hasDifZ_comp (f:=fun t=>(t,z))
    (HasDifZ.id.pair (.const z))

theorem toll_of_finite [GenericTheory] {b c} (r : F 0 = c)
    (u : ∀ᶠ t in nhdsZ 0, Gauge z c (F t) (b*|t|)) :
    Toll z e b := by
  subst c
  have a := of_eventually_nhdsZ k
  exact ⟨slope_bound a (u.mono fun _ m => m.pos),
    fun v hv => slope_bound (mixed_rate h k v) (u.mono fun _ m => m.var v hv)⟩

end

def look (c : Course K) (t a : K) : Course K :=
  fun y => sway (-t) (-a) (c (slide t a y))

theorem look_zero (c : Course K) : look c 0 0 = c := by
  funext y; simp only [look,neg_zero,sway_zero,slide_zero]

theorem look_time (c : Course K) (t) : look c t 0 = c.later t := by
  funext y
  simp [look,slide_time,sway_time,Course.later,sub_eq_add_neg]

section
variable [ArcTheory] {c : Course K} {z : Param K} (h : HolAt c z)
include h

theorem time_toll [GenericTheory] {b}
    (u : ∀ᶠ t in nhdsZ 0, Gauge z c (look c t 0) (b*|t|)) :
    Toll z c.timeError b := by
  simp only [look_time] at u
  refine toll_of_finite (F:=c.later) ?_ ?_ (by rw [←look_time,look_zero]) u
  · have i := HolAt.id (x:=((0:K),z))
    have m := i.snd.add (i.fst.smul (.const (axis 2)))
    have k : HolAt c (z + (0:K) • axis 2) := by simpa
    exact (k.comp (x:=((0:K),z)) (f:=fun y : K × Param K => later y.1 y.2) m).sub
      (i.fst.pair (.const (0 : Vec K × K)))
  · refine h.eventually.mono fun y hy => ?_
    have m : HasDifZ (fun t => later t y) 0 1 (axis 2) :=
      ((HasDifZ.const y).add (HasDifZ.id.smul (.const (axis 2)))).congr_value (by simp)
    have k : HolAt c (later 0 y) := by simpa [later]
    exact ((m.comp k).sub (HasDifZ.id.pair (.const 0))).congr_value
      (by simp [later,Course.timeError]; rfl)

omit h [ArcTheory] in
theorem yaw_dif [ElemTheory] {f : K → Vec K} {v} (m : HasDifZ f 0 1 v) :
    HasDifZ (fun a => yaw (-a) (f a)) 0 1 (v - spin (f 0)) := by
  have i := HasDifZ.id (x:=(0:K)) (v:=1) |>.neg
  apply hasDifZ_pi_iff.mpr
  intro j
  fin_cases j
  · exact ((i.cos.mul (m.apply 0)).sub (i.sin.mul (m.apply 1))).congr_value (by simp [spin])
  · exact ((i.sin.mul (m.apply 0)).add (i.cos.mul (m.apply 1))).congr_value
      (by simp [spin,sub_eq_add_neg,add_comm])
  · exact (m.apply 2).congr_value (by simp [spin])

variable [ElemTheory]

theorem yaw_rate : HasDifZ (fun a => look c 0 a z) 0 1 (c.yawError z) := by
  have m : HasDifZ (fun a => slide 0 a z) 0 1 (axis 0) :=
    ((HasDifZ.const z).add ((HasDifZ.id.smul (.const (axis 0))).add
      (.const ((0:K) • axis 2)))).congr_value (by simp)
  have k : HolAt c (slide 0 0 z) := by rwa [slide_zero]
  have d := m.comp k
  exact (((d.fst.add (.const (-0))).pair
    ((yaw_dif d.snd.fst).pair d.snd.snd))).congr_value
      (by simp [slide_zero,Course.yawError,Prod.ext_iff])

theorem look_hol : HolAt (Function.uncurry (look c 0)) (0,z) := by
  let f (y : K × Param K) := c (slide 0 y.1 y.2)
  have i := HolAt.id (x:=((0:K),z))
  have k : HolAt c (slide 0 0 z) := by rwa [slide_zero]
  have m : HolAt f (0,z) :=
    k.comp (f:=fun y : K × Param K => slide 0 y.1 y.2) (x:=(0,z)) (i.snd.add
      ((i.fst.smul (.const _)).add (.const _)))
  have s : HolAt K.sin (-0) := ⟨_,hol_sin _⟩
  have l : HolAt K.cos (-0) := ⟨_,hol_cos _⟩
  have ws := s.comp (f:=fun y : K × Param K => -y.1) (x:=(0,z)) i.fst.neg
  have wl := l.comp (f:=fun y : K × Param K => -y.1) (x:=(0,z)) i.fst.neg
  have n := m.snd.fst
  have w : HolAt (fun y => yaw (-y.1) (f y).2.1) (0,z) := by
    apply holAt_pi_iff.mpr
    intro j; fin_cases j
    · exact (wl.mul (n.apply 0)).sub (ws.mul (n.apply 1))
    · exact (ws.mul (n.apply 0)).add (wl.mul (n.apply 1))
    · exact n.apply 2
  exact (m.fst.add (.const _)).pair (w.pair m.snd.snd)

theorem yaw_toll [GenericTheory] {b}
    (u : ∀ᶠ t in nhdsZ 0, Gauge z c (look c 0 t) (b*|t|)) :
    Toll z c.yawError b :=
  toll_of_finite (look_hol h) (h.eventually.mono fun _ m => yaw_rate m) (look_zero _) u

end

/-- In particular one can estimate the back-shifted chart using
the comparison of the metric and its back-shift. -/
theorem Pose.look_eq [ArcTheory] [MatchAPI] {f g : Mold K} {i t a}
    (c : Pose f g i t a) {d} (r : Printed f d) (s : Printed g d)
    (fit : ∀ y, fitting f g i y) {z} (h : z ∈ field f.r.p) :
    look g.course t a =ᶠ[nhdsZ z] f.course := by
  refine (c.follow r s h fun _ _ => .of_forall fit).mono fun y e => ?_
  rw [look,e,sway_sway,neg_add_cancel,neg_add_cancel,sway_zero]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher
