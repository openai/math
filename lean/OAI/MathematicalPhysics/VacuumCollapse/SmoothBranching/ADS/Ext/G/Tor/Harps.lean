module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor.Chime
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Steering the phase extension

Labels identify the anchor cue (an angular point in a normalized
momentum section). Given a mode of the labels, we want to feed it
into mixed controls somewhere along the flight. There must be room
even at the fold; in particular we want the phase quiet in the
vertical (momentum) direction.

Away from the pole we feed near an equator crossing, off the fold,
and correct the phase extension directly. At very small amplitudes
we find a time by a two-sign argument based on the contact identity.
This works even at zero amplitude, where we are free to choose an
initial unit marking on the rotor disk.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor.Harps

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith RealArith
section

open ZoomCalc Set TS
open scoped FastAdd

variable [Zoom] (a : Harps)

def scene := {z | a.Flat z ∧ a.elapsed z ∈ hours}

def anchor (z : TS K) : TS K :=
  (a.flow (-a.elapsed z) (a.ξ z)).foot

def label (z : TS K) := vec3 z.L z.u z.v

def script (z : TS K) := label (a.anchor z)

def notch := a.w^5

def spike (x : K) : K :=
  x / (x*x + (guardBox a.notch (-(2*a.notch)) (2*a.notch) x)^2)

def nib (z : TS K) := a.spike (dpy a.reach z)

def ink (z : TS K) := difZ a.script z (ep 2)

/-- Phase argument (corrected extension). -/
def pen (z : TS K) :=
  a.script z - (a.reach z - z.2.1 1) • a.nib z • a.ink z

def touch (z : TS K) := difZ a.pen z (ep 2)

variable {r : ℝ} {z : TS K}

theorem notch_pos : 0 < a.notch := pow_pos a.wp _

theorem notch_low : Low 0 a.notch :=
  (a.longevity.pow 5).low.mono (by norm_num)

theorem spike_eq {x : K} (l : 3*a.notch ≤ |x|) : x * a.spike x = 1 := by
  have n := a.notch_pos
  have b := abs_pos.mp (lt_of_lt_of_le (by karith [n]) l)
  have e : guardBox a.notch (-(2*a.notch)) (2*a.notch) x = 0 :=
    Classical.byContradiction fun g => by karith [box_abs n g,n,l]
  rw [spike,e,zero_pow (by decide),add_zero,← mul_div_assoc,div_self (mul_ne_zero b b)]

section

theorem elapsed_ok [ArcTheory] : Melody a.scene r 998 a.elapsed :=
  (Tune.id.fst.sub (.const _)).melody fun _ hz => hz.2

variable [ArcTheory] [ElemTheory]

private theorem spike_ok (hr : 0 ≤ r) : Melody hours r 997 a.spike := by
  have x : Star (Mesh.disc 0 hours).pad 0 (fun x => x) := Light.id.star fun _ hx => hx
  have g := x.guard a.notch_low (-(2*a.notch)) (2*a.notch)
  unfold spike; simp only [sq]
  refine .of_zero (x.div ((x.mul x).add (g.mul g)) le_rfl (fun x _ => ?_)).fringe
    (Mesh.cozy_disc fun _ => near_hours le_rfl) hr
  rcases le_total |x| a.notch with h|h
  · rw [box_abs_one a.notch_pos (by karith [h])]
    exact low_coin (by karith [sq_nonneg x])
  · have e := a.notch_low.of_abs_le ((abs_of_pos a.notch_pos).trans_le h)
    exact ((e.mul e).mono (by norm_num)).of_abs_le
      ((abs_of_nonneg (mul_self_nonneg x)).trans_le
        (le_trans (le_add_of_nonneg_right (mul_self_nonneg _)) (le_abs_self _)))

theorem scene_cozy (hr : σG/1000 ≤ r) : (Mesh.disc r a.scene).Cozy :=
  Mesh.cozy_disc fun z hz y hy =>
    ⟨(a.look (e:=2) (by norm_num) hr).cozy.sub hz.1 hy,
      near_hours (r:=r) (by rarith [hr]) hz.2 (mem_disc.mpr (by
        rw [elapsed,elapsed,sub_sub_sub_cancel_right]
        exact (mem_disc.mp hy).fst))⟩

omit [ElemTheory] in
theorem cast_ok (hr : σG/1000 ≤ r) : Tune a.scene r 998 a.ξ :=
  ((a.good.melody_a hr).castTo (cozy_water (by rarith [hr]))).mono fun _ hz => a.well hz.1

theorem nib_ok (hr : σG/1000 ≤ r) : Melody a.scene r 997 a.nib :=
  let h := (a.reach_slope hr).mono (U:=a.scene) fun _ hz => a.well hz.1
  (a.spike_ok (by rarith [hr])).comp h.toTune fun _ hz => h.price hz

omit [ElemTheory] in
theorem gap_ok (hr : σG/1000 ≤ r) :
    Melody a.scene r 998 (fun z => a.reach z - z.2.1 1) :=
  ((a.rich hr).mono (fun _ hz => a.well hz.1)).sub
    ((Tune.id.snd.fst.apply 1).melody fun _ hz => interval_hours (Price.ofNat 2)
      (Price.ofNat 4) (Icc_subset_uIcc (hz.1.box a.look₂).r))

theorem label_ok (hr : 0 ≤ r) : Tune {z | z.Crown} r 998 label :=
  .pi (three ((Light.id.L sky_daylight).tune cozy_daylight hr)
    (sky_daylight.u.tune cozy_daylight hr)
    (sky_daylight.v.tune cozy_daylight hr))

omit [ElemTheory] in
theorem anchored (hz : a.Flat z) : (a.anchor z).Crown :=
  (a.flow_crown (a.deflect hz).crown _).foot

variable [IntegrationTheory] [GenericTheory]

theorem anchor_ok (hr : σG/1000 ≤ r) : Tune a.scene r 998 a.anchor :=
  (Light.id.foot.tune Mesh.cozy_disc_univ (by rarith [hr])).comp
    ((a.flow_ok hr).comp (a.elapsed_ok.neg.toTune.pair (a.cast_ok hr))
      (fun z hz => ⟨(show Price 0 (-a.elapsed z) from .neg hz.2),(a.deflect hz.1).crown⟩))
    (mapsTo_univ ..)

theorem script_ok (hr : σG/1000 ≤ r) : Tune a.scene r 998 a.script :=
  (label_ok (by rarith [hr])).comp (a.anchor_ok hr) (fun _ hz => a.anchored hz.1)

theorem ink_ok (hr : σG/1000 ≤ r) : Melody a.scene r 997 a.ink :=
  (a.script_ok hr).diff (a.scene_cozy hr) (price_ep 2)

theorem pen_ok (hr : σG/1000 ≤ r) : Tune a.scene r 997 a.pen :=
  ((a.script_ok hr).down (by decide)).sub (((a.gap_ok hr).down (by decide)).smul
    ((a.nib_ok hr).smul (a.ink_ok hr))).toTune

theorem touch_ok (hr : σG/1000 ≤ r) : Melody a.scene r 996 a.touch :=
  (a.pen_ok hr).diff (a.scene_cozy hr) (price_ep 2)

theorem touch_eq (hz : z ∈ a.scene) (e : z.2.1 1 = a.reach z) :
    a.touch z = (1 - dpy a.reach z * a.nib z) • a.ink z := by
  let h : HasDifZ (fun z : TS K => z.2.1 1) z (ep 2) 0 :=
    (HasDifZ.id (x:=z) (v:=ep 2)).snd.fst.apply 1
  have g := (((a.rich a.base).quiet (a.well hz.1)).hol.hasDifZ _).sub h
  have i := (((a.nib_ok a.base).smul (a.ink_ok a.base)).quiet hz).hol.hasDifZ (ep 2)
  refine ((((a.script_ok a.base).quiet hz).hol.hasDifZ _).sub (g.smul i)).difZ.trans ?_
  rw [sub_zero,e,sub_self,zero_smul,add_zero,sub_smul,one_smul,mul_smul]
  rfl

end

/-! ## A flight -/

def soar (z : TS K) (t : K) := a.back (a.flow t z)

theorem elapsed_soar (hz : a.Cue z) (t) : a.elapsed (a.soar z t) = t := hz.elapsed t

section
variable [ArcTheory] [IntegrationTheory] [GenericTheory] (hz : a.Cue z) {t : K}
include hz

theorem soar_eq (t) : a.ξ (a.soar z t) = a.flow t z := a.right (a.stay hz.deep _)

theorem soaring (ht : t ∈ hours) : a.soar z t ∈ a.scene :=
  ⟨a.back_flat (a.stay hz.deep t),(a.elapsed_soar hz t).symm ▸ ht⟩

theorem reach_soar (t) : (a.soar z t).2.1 1 = a.reach (a.soar z t) :=
  a.reach_back (hz.tide.flow t)

theorem anchor_soar (t) : a.anchor (a.soar z t) = z := by
  rw [anchor,a.soar_eq hz,a.elapsed_soar hz,← a.flow_add hz.deep.crown,add_neg_cancel,
    a.flow_zero hz.deep.crown,hz.foot]

theorem pen_soar (t) : a.pen (a.soar z t) = label z := by
  rw [pen,a.reach_soar hz,sub_self,zero_smul,sub_zero,script,a.anchor_soar hz]

end

abbrev flight (r : ℝ) := (Mesh.disc r ({z | a.Deep z} ×ˢ hours)).pad

theorem soar_ok [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory]
    (hr : σG/1000 ≤ r) :
    Light (a.flight r) r (Function.uncurry a.soar) :=
  let p : Tune _ r 998 (fun x : TS K × K => x) := Tune.id (S:={z | a.Deep z} ×ˢ hours)
  let g := (a.flow_ok hr).comp (p.snd.pair p.fst)
    (fun _ hx => ⟨hx.2,hx.1.crown⟩)
  (a.back_light hr).comp (g.map (fun _ hx => a.stay hx.1 _))

/-! ## Longitude shifts -/

theorem label_lon (z φ) : label (z+slide 0 φ) = label z + vec3 φ 0 0 := by
  simp only [label,← Motion.act_shift,Motion.L_act,Motion.u_act,Motion.v_act]
  change vec3 (1*z.L+φ) (1*z.u) (1*1*z.v) = _
  simp only [one_mul]
  exact funext (three rfl (add_zero _).symm (add_zero _).symm)

theorem elapsed_lon (z φ) : a.elapsed (z+slide 0 φ) = a.elapsed z := by
  change z.1+0-_ = _
  rw [add_zero]
  rfl

section
variable {φ : K} (h : Slides (2*K.pi) φ)
include h

theorem flow_lon (t z) : a.flow t (z+slide 0 φ) = a.flow t z + slide 0 φ := by
  rw [← Motion.act_shift,a.flow_act (.shift ⟨.zero,h⟩),Motion.act_shift]

theorem anchor_lon (z) : a.anchor (z+slide 0 φ) = a.anchor z + slide 0 φ := by
  have e : a.ξ (z+slide 0 φ) = a.ξ z + slide 0 φ := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp only [ξ,castTo,a.grad_lon h]
    exact add_right_comm ..
  rw [anchor,e,a.flow_lon h,a.elapsed_lon,← Motion.act_shift,Motion.foot_act,Motion.act_shift]
  rfl

theorem script_lon (z) : a.script (z+slide 0 φ) = a.script z + vec3 φ 0 0 := by
  rw [script,a.anchor_lon h,label_lon]
  rfl

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]

theorem ink_lon (hz : z ∈ a.scene) : a.ink (z+slide 0 φ) = a.ink z := by
  have g := (((a.script_ok a.base).quiet hz).hol.hasDifZ (ep 2)).add (.const (vec3 φ 0 0))
  rw [add_zero] at g
  exact (g.congr_line (.of_forall fun t => by rw [add_right_comm z (slide ..),a.script_lon h])).difZ

theorem pen_lon (hz : z ∈ a.scene) :
    a.pen (z+slide 0 φ) = a.pen z + vec3 φ 0 0 := by
  rw [pen,pen,a.script_lon h,a.reach_lon h,a.ink_lon h hz,
    show (z+slide 0 φ).2.1 1 = z.2.1 1 from add_zero _]
  simp only [nib,a.slope_lon h]
  exact add_sub_right_comm ..

theorem touch_lon (hz : z ∈ a.scene) : a.touch (z+slide 0 φ) = a.touch z := by
  have g := (((a.pen_ok a.base).quiet hz).hol.hasDifZ (ep 2)).add (.const (vec3 φ 0 0))
  rw [add_zero] at g
  refine (g.congr_line (eventually_nhdsZ_iff.mpr ⟨a.ρ+1,fun t ht => ?_⟩)).difZ
  rw [add_right_comm z (slide ..),a.pen_lon h ((a.scene_cozy a.base).sub hz ?_)]
  apply mem_disc.mpr
  rw [add_sub_cancel_left]
  rw [sub_zero] at ht
  exact (ht.smul (price_ep 2)).high (by linarith)

omit [ElemTheory] in
theorem soar_lon (hz : a.Deep z) (g : a.Deep (z+slide 0 φ)) (t) :
    a.soar (z+slide 0 φ) t = a.soar z t + slide 0 φ := by
  have k := a.stay g t
  rw [a.flow_lon h,← Motion.act_shift] at k
  rw [soar,a.flow_lon h,← Motion.act_shift,a.back_act (.shift ⟨.zero,h⟩) (a.stay hz t) k,
    Motion.act_shift]
  rfl

end

/-! ## The sign marker

At the moving foot, vary mixed momentum vertically (fixed position).
Between consecutive equator crossings we find a zero of `flagpole`.
Here the variation preserves I and c infinitesimally. Thus it has
an explicit disk direction; contact determines the longitude component
too. Keeping track of the scalar multiplier `liftArm` is crucial.
-/

def cosine (z : TS K) := K.cos (z.2.1 2)

def arm (z : TS K) := z.I*cosine z - z.v*py z

def flagpole (z w : TS K) (x y : K) :=
  y*cosine z + x*arm z*w.2.1 2

def liftArm (z : TS K) (x : K) :=
  x*arm z / cosine z^2

theorem arm_pos (h : z.Crown) : 0 < arm z := by
  apply pos_of_mul_pos_left _ h.cos_pos.le
  unfold arm cosine py
  karith [h.c_sq * z.I, h.v_mul * z.v, pow_pos h.c_pos 2 * h.I_pos]

structure Variation (z w : TS K) : Prop where
  p : w.2.2 0 = 0
  q : w.2.2 2 = 1
  pair : z.2.2 0 * w.2.1 0 + z.2.2 2 * w.2.1 2 = 0

structure Mark (z : TS K) (d x y : K) : Prop where
  u : z.u = d*x
  v : z.v = d*y
  one : x^2+y^2 = 1

theorem Mark.ne {w d x y} (m : Mark z d x y) (h : z.Crown) (e : flagpole z w x y = 0) :
    x ≠ 0 := by
  rintro rfl
  rw [flagpole,zero_mul,zero_mul,add_zero] at e
  have n := (mul_eq_zero.mp e).resolve_right h.cos_pos.ne'
  subst y
  karith [m.one]

section

variable [ArcTheory] [ElemTheory] {w : TS K} {d x y : K}

def long (c d : K) := -d/(c*(1+c))

local notation "j" => liftArm z x

theorem Variation.turn (v : Variation z w) (h : z.Crown) (m : Mark z d x y)
    (e : flagpole z w x y = 0) :
    difZ TS.c z w = 0 ∧ j * difZ TS.L z w = long z.c d ∧
      j * difZ TS.u z w = -y ∧ j * difZ TS.v z w = x := by
  simp only [flagpole,arm,cosine,py] at e
  have l : difZ TS.I z w = 0 := by
    apply mul_left_cancel₀ (pow_pos h.cos_pos 2).ne'
    rw [h.dI,v.p,v.q]
    rw [m.v,m.u]
    rw [m.v] at e
    karith [e*d]
  have r := h.d_c_mul w
  rw [l,v.p,mul_zero,add_zero,neg_zero] at r
  refine ⟨(mul_eq_zero.mp r).resolve_right h.I_pos.ne', ?_⟩
  have g : j * K.cos (z.2.1 2)^2 = x * (z.I*K.cos (z.2.1 2)-z.v*z.2.2 2) :=
    div_mul_cancel₀ _ (pow_pos h.cos_pos 2).ne'
  have s : j * difZ TS.u z w = -y := by
    rw [Crown.du]
    apply mul_left_cancel₀ h.cos_pos.ne'
    karith [e,g * w.2.1 2]
  have t : j * difZ TS.v z w = x := by
    have f := h.d_v_mul w
    rw [l,v.q] at f
    apply mul_left_cancel₀ (mul_pos h.cos_pos h.I_pos).ne'
    rw [Crown.du] at s
    have n : z.u*y = z.v*x := by rw [m.u,m.v]; karith
    karith [g, f * (j * K.cos (z.2.1 2)), s * (z.u*z.2.2 2), n * z.2.2 2]
  refine ⟨?_,s,t⟩
  rw [long,eq_div_iff (mul_pos h.c_pos (add_pos zero_lt_one h.c_pos)).ne']
  have b := h.contact w
  rw [v.pair,m.u,m.v,mul_zero,eq_comm,mul_eq_zero] at b
  karith [b.resolve_left h.I_pos.ne' * j, s * (d*y), t * (d*x), m.one * d]

end

def breeze (z : TS K) := difZ a.ξ z (ep 2)

section

variable [ArcTheory]

private theorem regular (hz : a.Flat z) : HolAt a.b.A z :=
  ((a.good.melody_a a.base).quiet (a.well hz)).hol

theorem variation (hz : a.Flat z) (hp : z.2.2 1 = 0) : Variation (a.ξ z) (a.breeze z) := by
  have l : Lofted univ a.b.A := lofted_rehom _ _
  have e : (a.breeze z).2.2 = (ep 2).2.2 :=
    congrArg (fun v => v.2.2) (hasDifZ_cast (a.regular hz) (ep 2)).difZ
  refine ⟨by rw [e]; rfl, by rw [e]; rfl, ?_⟩
  have g := l.contact (v:=ep 2) (a.regular hz) rfl
  rw [show (ep 2).2.1 = 0 by rfl, dotProduct_zero, dotProduct,Fin.sum_univ_three,hp,
    zero_mul,add_zero] at g
  exact g

end

/-! ## Angular variation of the label -/

def returnAngle (z : TS K) := a.pace (-a.elapsed z) (z.1,(a.ξ z).c)

def spin (v : TS K) (p : K × K) :=
  vec3 (v.L-p.1+p.2) (rx v.u v.v p.1) (ry v.u v.v p.1)

theorem spin_eq [ArcTheory] (hz : a.Flat z) : spin (a.ξ z) (a.returnAngle z) = a.script z :=
  let m := a.aim (a.deflect hz).crown (-a.elapsed z)
  funext (three m.L.symm m.u.symm m.v.symm)

section
variable [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
variable (hz : z ∈ a.scene) (dc : difZ TS.c (a.ξ z) (a.breeze z) = 0)
include hz dc

theorem still : HasDifZ a.returnAngle z (ep 2) 0 := by
  let k := (a.deflect hz.1).crown
  have h : HasDifZ (fun z => (-a.elapsed z,z.1,(a.ξ z).c)) z (ep 2) 0 :=
    let e : HasDifZ (fun z : TS K => z.1) z (ep 2) 0 :=
      (HasDifZ.id (x:=z) (v:=ep 2)).fst
    .pair (((e.sub (.const _)).neg).congr_value (by simp)) (e.pair
      (((((a.cast_ok a.base).quiet hz).hol.hasDifZ _).comp k.holAt_c).congr_value dc))
  refine (h.comp ((a.pace_ok a.base).quiet ?_).hol).congr_value ?_
  · exact ⟨(show Price 0 (-a.elapsed z) from .neg hz.2), key k⟩
  · simp

theorem curlicue :
    let x := difZ TS.u (a.ξ z) (a.breeze z)
    let y := difZ TS.v (a.ξ z) (a.breeze z)
    a.ink z = vec3 (difZ TS.L (a.ξ z) (a.breeze z))
      (rx x y (a.returnAngle z).1) (ry x y (a.returnAngle z).1) := by
  let g := a.still hz dc
  let k := (a.deflect hz.1).crown
  let v : HasDifZ a.ξ z (ep 2) (a.breeze z) := ((a.cast_ok a.base).quiet hz).hol.hasDifZ _
  let u := v.comp k.holAt_u
  let y := v.comp k.holAt_v
  refine HasDifZ.difZ (HasDifZ.congr (f:=fun z => spin (a.ξ z) (a.returnAngle z))
    (hasDifZ_pi_iff.mpr (three ?_ ?_ ?_)) ?_)
  · exact (((v.comp k.holAt_L).sub g.fst).add g.snd).congr_value (by simp [vec3])
  · exact ((u.mul g.fst.cos).add (y.mul g.fst.sin)).congr_value (by simp; rfl)
  · exact ((y.mul g.fst.cos).sub (u.mul g.fst.sin)).congr_value (by simp; rfl)
  · exact eventually_nhdsZ_iff.mpr ⟨a.ρ+1,fun _ e =>
      a.spin_eq ((a.scene_cozy a.base).sub hz (mem_disc.mpr (e.high (by linarith)))).1⟩

omit dc in
theorem arrow {d p} (m : Mark (a.ξ z) d (K.sin p) (K.cos p)) (g : z.2.2 1 = 0)
    (e : flagpole (a.ξ z) (a.breeze z) (K.sin p) (K.cos p) = 0) :
    liftArm (a.ξ z) (K.sin p) • a.ink z = vec3 (long (a.ξ z).c d)
      (-K.cos (p+(a.returnAngle z).1)) (K.sin (p+(a.returnAngle z).1)) := by
  obtain ⟨c,l,u,v⟩ := (a.variation hz.1 g).turn (a.deflect hz.1).crown m e
  rw [a.curlicue hz c, K.cos_add,K.sin_add]
  have x {m n r y w t : K} (a : m*n = -w) (b : m*r = y) :
      m * rx n r t = -(w*K.cos t-y*K.sin t) ∧ m * ry n r t = y*K.cos t+w*K.sin t := by
    rw [← neg_eq_iff_eq_neg.mpr a, ← b, rx,ry]
    constructor <;> karith
  exact funext (three l (x u v).1 (x u v).2)

end

/-! ## Two half-laps -/

def angle (z : TS K) (p t : K) := p + (a.pace t (z.1,z.c)).1

theorem marking (z : TS K) :
    ∃ d p, 0 ≤ d ∧ |p| ≤ K.pi ∧ Mark z d (K.sin p) (K.cos p) := by
  obtain ⟨t,x,y⟩ := polar (K.sqrt_nonneg _) (K.sq_sqrt
    (add_nonneg (sq_nonneg z.v) (sq_nonneg z.u)))
  obtain ⟨p,⟨n,h,e⟩,b⟩ := centered (p:=2*K.pi) (by karith [K.pi_pos]) t
  refine ⟨_,p,K.sqrt_nonneg (z.v^2+z.u^2),by karith [b], ?_⟩
  rw [show p = t+n*(2*K.pi) by karith [e],K.sin_add_int_mul_two_pi t h,K.cos_add_int_mul_two_pi t h]
  exact ⟨y.symm,x.symm,K.sin_sq_add_cos_sq _⟩

theorem forward (hz : z.Crown) {d p} (m : Mark z d (K.sin p) (K.cos p)) (t) :
    Mark (a.flow t z) d (K.sin (a.angle z p t)) (K.cos (a.angle z p t)) := by
  refine ⟨?_,?_,K.sin_sq_add_cos_sq _⟩
  · rw [(a.aim hz t).u,rx,m.u,m.v,angle,K.sin_add]; karith
  · rw [(a.aim hz t).v,ry,m.u,m.v,angle,K.cos_add]; karith

def laps : Set K := Icc (-80) 80

theorem laps_hours : laps ⊆ hours := fun _ h =>
  interval_hours (Price.ofNat 80).neg (Price.ofNat 80) (Icc_subset_uIcc h)

structure Wrap (f : K → K) : Prop where
  mono : StrictMonoOn f laps
  covers : Icc (-K.pi) K.pi ⊆ f '' laps

section
variable [ArcTheory] [IntegrationTheory] [GenericTheory] (hz : a.Deep z)
include hz

theorem angle_lift (p) : LiftsOn (a.angle z p) hours :=
  (LiftsOn.const _).add ((a.pace_ok a.base).lift.comp (.pair .id (.const _))
    (fun _ ht => ⟨ht,key hz.crown⟩)).fst

private theorem rise {x y} (hx : x ∈ laps) (hy : y ∈ laps) (h : x < y) (p) :
    0.18*(y-x) < a.angle z p y - a.angle z p x := by
  let s (t) := (a.speed (z.1+t,z.c)).1
  have k (t) : HasDifZ (a.angle z p) t 1 (s t) :=
    ((HasDifZ.const _).add (a.pace_time (key hz.crown) t).fst).congr_value (zero_add _)
  obtain ⟨t,_,e⟩ := mean_valueZ h ((a.angle_lift hz p).mono
    ((Icc_subset_Icc hx.1 hy.2).trans laps_hours)) (fun t _ => k t)
  rw [e]
  refine mul_lt_mul_of_pos_right ?_ (sub_pos.mpr h)
  have b : |(a.speed ((a.flow t z).1,(a.flow t z).c)).1 - nu| ≤ 1e-8 :=
    (a.accurate (a.deep_flat (a.stay hz t))).2.2.1
  rw [a.flow_c hz.crown,flow_add_time] at b
  unfold s
  karith [(abs_le.mp b).1,nu_bounds.1]

theorem wrap {p} (b : |p| ≤ K.pi) : Wrap (a.angle z p) := by
  refine ⟨fun x hx y hy e => by karith [a.rise hz hx hy e p,e],?_⟩
  intro x hx
  have l : (-80 : K) ≤ 80 := by karith
  change x ∈ _ '' Icc (-80) 80
  rw [← uIcc_of_le l]
  refine intermediate_valueZ ((a.angle_lift hz p).mono (by rw [uIcc_of_le l]; exact laps_hours))
    (Icc_subset_uIcc ?_)
  have m : 0 ∈ laps := ⟨by karith,by karith⟩
  have e : a.angle z p 0 = p := by
    rw [angle,a.pace_zero (key hz.crown),Prod.fst_zero,add_zero]
  constructor
  · karith [a.rise hz ⟨le_rfl,l⟩ m (by karith) p,e,(abs_le.mp b).2,hx.1,pi_bounds.2]
  · karith [a.rise hz m ⟨l,le_rfl⟩ (by karith) p,e,(abs_le.mp b).1,hx.2,pi_bounds.2]

end

/-! ## Opposite signs force a zero -/

theorem tie [IntegrationTheory] {f test val : K → K}
    (m : Wrap f) (h : LiftsOn test laps) (v : LiftsOn val laps)
    (top : ∀ t ∈ laps, f t = 0 → 0 ≤ test t)
    (bot : ∀ t ∈ laps, f t = K.pi ∨ f t = -K.pi → test t ≤ 0)
    {d : K}
    (turns : ∀ t ∈ laps, test t = 0 → ∃ j, 0 < K.sin (f t)*j ∧ j*val t = d) :
    ∃ t ∈ laps, val t = 0 := by
  have k := K.pi_pos
  have l : -K.pi ≤ K.pi := by karith [k]
  obtain ⟨x,hx,ex⟩ := m.covers ⟨le_rfl,l⟩
  obtain ⟨y,hy,ey⟩ := m.covers ⟨neg_nonpos.mpr k.le,k.le⟩
  obtain ⟨z,hz,ez⟩ := m.covers ⟨l,le_rfl⟩

  have step {x y} (hx : x ∈ laps) (hy : y ∈ laps) (l : f x ≤ f y)
      (e : 0 ∈ uIcc (test x) (test y)) :
      ∃ t ∈ laps, f x ≤ f t ∧ f t ≤ f y ∧ ∃ j, 0 < K.sin (f t)*j ∧ j*val t = d := by
    have b := (m.mono.le_iff_le hx hy).mp l
    have c : uIcc x y ⊆ laps := by rw [uIcc_of_le b]; exact Icc_subset_Icc hx.1 hy.2
    obtain ⟨t,ht,r⟩ := intermediate_valueZ (h.mono c) e
    have g := c ht
    rw [uIcc_of_le b] at ht
    exact ⟨t,g,(m.mono.le_iff_le hx g).mpr ht.1,(m.mono.le_iff_le g hy).mpr ht.2,turns _ g r⟩

  have a := step hx hy (by karith [ex,ey,k]) (mem_uIcc_of_le (bot _ hx (.inr ex)) (top _ hy ey))
  have b := step hy hz (by karith [ey,ez,k]) (mem_uIcc.mpr (.inr ⟨bot _ hz (.inl ez),top _ hy ey⟩))
  rw [ex,ey] at a
  rw [ey,ez] at b
  obtain ⟨t,ht,p,q,i,s,e⟩ := a
  obtain ⟨u,hu,p',q',j,s',e'⟩ := b
  have jt : 0 < j := pos_of_mul_pos_right s' (K.sin_nonneg_of_nonneg_of_le_pi p' q')
  have it : 0 < -i := pos_of_mul_pos_right (lt_of_lt_of_eq s (neg_mul_neg ..).symm)
    (by rw [← K.sin_neg]; exact K.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr q) (by karith [p]))
  have n : 0 ∈ uIcc (val t) (val u) := by
    rw [mem_uIcc]
    rcases le_total 0 d with r|r
    · exact .inl ⟨le_of_mul_le_mul_left (by karith [e,r]) it,le_of_mul_le_mul_left (by karith [e',r]) jt⟩
    · exact .inr ⟨le_of_mul_le_mul_left (by karith [e',r]) jt,le_of_mul_le_mul_left (by karith [e,r]) it⟩
  have c : uIcc t u ⊆ laps := by
    rw [uIcc_of_le ((m.mono.le_iff_le ht hu).mp (q.trans p'))]
    exact Icc_subset_Icc ht.1 hu.2
  obtain ⟨w,hw,d⟩ := intermediate_valueZ (v.mono c) n
  exact ⟨w,c hw,d⟩

section

def chord (z : TS K) (p t : K) :=
  flagpole (a.flow t z) (a.breeze (a.soar z t))
    (K.sin (a.angle z p t)) (K.cos (a.angle z p t))

variable [ArcTheory] [IntegrationTheory] [GenericTheory] (hz : a.Cue z)
include hz

theorem angle_return (p t) :
    a.angle z p t + (a.returnAngle (a.soar z t)).1 = p := by
  have h := a.pace_add (key hz.deep.crown) t (-t)
  rw [add_neg_cancel,a.pace_zero (key hz.deep.crown)] at h
  rw [returnAngle,a.elapsed_soar hz,a.soar_eq hz,a.flow_c hz.deep.crown]
  change p + _ + (a.pace (-t) (z.1+t,z.c)).1 = p
  rw [add_assoc,← Prod.fst_add,← h,Prod.fst_zero,add_zero]

variable [ElemTheory]

private theorem fly_lift : LiftsOn (a.soar z) laps :=
  (a.soar_ok a.base).lift.comp ((LiftsOn.const z).pair .id)
    (fun _ ht => ⟨hz.deep,laps_hours ht⟩)

theorem chord_lift (p) : LiftsOn (a.chord z p) laps :=
  let u := (a.angle_lift hz.deep p).mono laps_hours
  let f : LiftsOn (fun t => a.flow t z) laps :=
    (a.flow_ok a.base).lift.comp (LiftsOn.id.pair (.const z))
      (fun _ ht => ⟨laps_hours ht,hz.deep.crown⟩)
  let c := (f.snd.fst.apply 2).cos
  let g : MapsTo (fun t => a.flow t z) laps daylight.pad.s :=
    fun _ _ => a.flow_crown hz.deep.crown _
  let j := ((sky_daylight.I.lift.comp f g).mul c).sub
    ((sky_daylight.v.lift.comp f g).mul (f.snd.snd.apply 2))
  let q := ((a.cast_ok a.base).diff (a.scene_cozy a.base) (price_ep 2)).lift.comp
    (a.fly_lift hz) (fun _ ht => a.soaring hz (laps_hours ht))
  (u.cos.mul c).add ((u.sin.mul j).mul (q.snd.fst.apply 2))

theorem zero_ink {d p} (m : Mark z d (K.sin p) (K.cos p)) (b : |p| ≤ K.pi)
    (k : KV 3 →ₗ[K] K) :
    ∃ t ∈ laps, k (a.ink (a.soar z t)) = 0 := by
  refine tie (a.wrap hz.deep b) (a.chord_lift hz p)
    (((a.ink_ok a.base).lift.comp (a.fly_lift hz)
      (fun _ ht => a.soaring hz (laps_hours ht))).linear k)
    ?_ ?_ (d:=k (vec3 (long z.c d) (-K.cos p) (K.sin p))) ?_
  · intro t _ e
    rw [chord,flagpole,e,K.sin_zero,K.cos_zero,zero_mul,zero_mul,add_zero,one_mul]
    exact (a.flow_crown hz.deep.crown t).cos_pos.le
  · rintro t _ (e | e) <;>
      simp only [chord,flagpole,e,K.sin_pi,K.cos_pi,K.sin_neg,K.cos_neg,neg_zero,zero_mul,add_zero,
        neg_one_mul,neg_nonpos] <;> exact (a.flow_crown hz.deep.crown t).cos_pos.le
  intro t ht e
  have g := a.forward hz.deep.crown m t
  have w := a.flow_crown hz.deep.crown t
  have f : (a.soar z t).2.2 1 = 0 := congrArg (fun z => z.2.2 1) hz.foot.symm
  refine ⟨liftArm (a.flow t z) (K.sin (a.angle z p t)), ?_, ?_⟩
  · rw [liftArm,← mul_div_assoc,← mul_assoc,← sq]
    exact div_pos (mul_pos (sq_pos_of_ne_zero (g.ne w e)) (arm_pos w)) (pow_pos w.cos_pos 2)
  · rw [← smul_eq_mul,← map_smul]
    have h := a.arrow (a.soaring hz (laps_hours ht)) (p:=a.angle z p t) (d:=d)
    rw [a.soar_eq hz,a.flow_c hz.deep.crown,a.angle_return hz] at h
    rw [h g f e]

end

/-! ## Latitude control and the off-axis case -/

theorem tide_q (hz : a.Tide z) : |py z| < 17.18 := by
  have h := hz.deep.crown
  have e := h.c_mul
  rw [hz.p] at e
  have b : z.I ≤ 17.19 := by karith [hz.deep.c.rough * h.I_pos,e]
  have k := pow_le_pow_left₀ z.I_nonneg b 2
  rw [I_sq,hz.p,neg_div,neg_sq] at k
  have d : 1 ≤ 1/K.cos (z.2.1 2) := by
    rw [le_div_iff₀ h.cos_pos,one_mul]
    exact (le_abs_self _).trans (K.abs_cos_le_one _)
  refine lt_of_pow_lt_pow_left₀ 2 (by karith) ?_
  rw [sq_abs,py]
  karith [k,pow_le_pow_left₀ zero_le_one d 2]

theorem wispy : a.w ≤ 0.001 := a.ws.trans a.small

theorem wisps {m n : ℕ} (e : n < m) : a.w^m ≤ 0.001*a.w^n := by
  refine le_trans (pow_le_pow_of_le_one a.wp.le (by karith [a.wispy]) e) ?_
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right a.wispy (pow_pos a.wp n).le

theorem tide_lat (hz : a.Tide z) (e : |z.u| ≤ a.w^3) :
    |z.2.1 2| ≤ 2*|z.u| := by
  have h := hz.deep.crown
  have k := K.abs_arctan_sub_arctan_le (z.u/K.cos (z.2.1 2)) 0
  rw [show K.arctan (z.u/_) = _ from K.arctan_tan h.lat,K.arctan_zero,sub_zero,sub_zero,
    abs_div,abs_of_pos h.cos_pos] at k
  have g : |z.u| ≤ 0.001 := by karith [e,a.wisps (show 0 < 3 by decide)]
  have b : 0.5 ≤ K.cos (z.2.1 2) := by
    refine le_of_sq_le_sq ?_ h.cos_pos.le
    have l : z.u^2 + _ = 1 := K.sin_sq_add_cos_sq _
    karith [l,sq_le_sq.mpr (g.trans (le_abs_self _))]
  exact k.trans ((div_le_iff₀ h.cos_pos).mpr (by karith [b*abs_nonneg z.u]))

section
variable [ArcTheory] [IntegrationTheory] [GenericTheory] (hz : a.Tide z)
include hz

private theorem fair_back (y) (l : |y| < 2*a.w^2) :
    Vitric.Fair false a.s y (py z)
      (Vitric.scan a.b z.1 ((a.back z).2.1 0) ((a.back z).2.1 1) y (py z)) :=
  a.fair _ _ ⟨(a.back_r hz).trans_lt (by karith [a.sp]),l,a.tide_q hz⟩

open ZoomCalc.Cart

theorem swift (e : |z.u| ≤ a.w^3) :
    |(a.back z).2.1 2| ≤ 3*|z.u| + 2*a.w^6 := by
  let d := a.delta z
  let g := vec3 (d 0) (d 1) (-z.2.1 2)
  obtain ⟨hd,f⟩ := a.solved hz.deep
  have k := a.tide_lat hz e
  have hg : g ∈ a.cube := three (hd 0) (hd 1)
    (show |-z.2.1 2| ≤ 2*a.s by
      rw [abs_neg]; karith [k,e,a.wisps (show 1<3 by decide),a.ws,a.sp])
  have q : move z g = curve z.1 ((a.back z).2.1 0) ((a.back z).2.1 1) 0 (py z) :=
    Prod.ext rfl (Prod.ext (funext (three rfl rfl (add_neg_cancel _)))
      (congrArg (fun z => z.2.2) (a.probe_back hz).symm))
  have n : |a.task z g 2| ≤ a.w^6 := by
    rw [task,q,Pi.neg_apply,abs_neg]
    exact (a.fair_back hz 0 (by rw [abs_zero]; karith [pow_pos a.wp 2])).2.2

  have b := abs_nonneg ((a.back z).2.1 2)
  have c : size (d-g) ≤ |(a.back z).2.1 2| := by
    have h (x : K) : |x-x| ≤ |(a.back z).2.1 2| := by rw [sub_self,abs_zero]; exact b
    have m : ∀ i, |d i - g i| ≤ |(a.back z).2.1 2| :=
      three (h _) (h _) (le_of_eq (congrArg abs
        ((sub_neg_eq_add _ _).trans (add_comm ..))))
    exact size_le_iff.mpr ⟨b,fun i => m i.1⟩
  have l := a.task_lip hz.deep _ hd _ hg
  rw [f] at l
  have cl : |d 2 - a.task z g 2| ≤ 1e-8*|(a.back z).2.1 2| :=
    (abs_coord_le_size (d - a.task z g) (show Index (KV 3) from ⟨2,()⟩)).trans
      (l.trans (mul_le_mul_of_nonneg_left c (by karith)))
  have m : |(a.back z).2.1 2| ≤ _ := abs_add_le (z.2.1 2) (d 2)
  karith [k,m,n,cl,abs_sub_abs_le_abs_sub (d 2) (a.task z g 2),
    abs_nonneg z.u, pow_pos a.wp 6]

theorem large_slope (e : z.u = 0) (v : a.w^3 < z.v) :
    3*a.notch ≤ |dpy a.reach (a.back z)| := by
  have h := hz.deep.crown
  have p := pow_pos a.wp 3
  have west := h.c_mul
  rw [hz.p] at west
  have i : 1 ≤ z.I := by karith [west,h.c_le*h.I_pos]
  have q : a.w^3 < py z := by
    rw [py]
    apply lt_of_mul_lt_mul_left _ h.cos_pos.le
    rw [← h.v_mul]
    karith [v,i*(p.trans v),((le_abs_self _).trans (K.abs_cos_le_one (z.2.1 2)))*p]
  have k := a.swift hz (by rw [e,abs_zero]; exact p.le)
  rw [e,abs_zero] at k
  have y : |(a.back z).2.1 2| < 2*a.w^5 :=
    by karith [k,a.wisps (show 5 < 6 by decide),pow_pos a.wp 5]
  have b : 0.5*a.w^3 < |py z| := by karith [p,q,le_abs_self (py z)]
  have l := (a.fair_back hz _ (y.trans_le (by
    karith [a.wisps (show 2 < 5 by decide),pow_pos a.wp 2]))).1 (.inr ⟨b,y⟩)
  have s : py z * dpy a.reach (a.back z) ≤ -(a.s^2)*(py z)^2 := by
    rw [← a.probe_back hz,probe_curve]
    exact l
  have d : a.s^2*py z ≤ |dpy a.reach (a.back z)| := by
    refine le_trans ?_ (neg_le_abs _)
    exact le_of_mul_le_mul_left (by karith [s]) (p.trans q)
  have m : a.w ≤ a.s^2 := pow_le_pow_of_le_one a.sp.le (by karith [a.small]) (by decide)
  unfold notch
  karith [d,q*a.wp,m*(p.trans q),a.wisps (show 4 < 5 by decide),pow_pos a.wp 4]

end

variable [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory]

theorem steer (hz : a.Cue z) (k : KV 3 →ₗ[K] K) :
    ∃ t ∈ laps, |(a.soar z t).2.1 2| ≤ 4*a.w^3 ∧ k (a.touch (a.soar z t)) = 0 := by
  obtain ⟨d,p,h,b,m⟩ := marking z
  have e (t) (g : |(a.flow t z).u| ≤ a.w^3) : |(a.soar z t).2.1 2| ≤ 4*a.w^3 :=
    (a.swift (hz.tide.flow t) g).trans (by
      karith [g,a.wisps (show 3 < 6 by decide),pow_pos a.wp 3])
  have f (t) (ht : t ∈ laps) := a.touch_eq (a.soaring hz (laps_hours ht)) (a.reach_soar hz t)
  rcases le_or_gt d (a.w^3) with l|l
  · obtain ⟨t,ht,g⟩ := a.zero_ink hz m b k
    refine ⟨t,ht,e t ?_, by rw [f _ ht,map_smul,g,smul_zero]⟩
    rw [(a.forward hz.deep.crown m t).u,abs_mul,abs_of_nonneg h]
    exact le_trans (mul_le_of_le_one_right h (K.abs_sin_le_one _)) l
  · obtain ⟨t,ht,g⟩ := (a.wrap hz.deep b).covers
      ⟨neg_nonpos.mpr K.pi_pos.le,K.pi_pos.le⟩
    have j := a.forward hz.deep.crown m t
    have u : (a.flow t z).u = 0 := by rw [j.u,g,K.sin_zero,mul_zero]
    have v := a.large_slope (hz.tide.flow t) u (by rw [j.v,g,K.cos_zero,mul_one]; exact l)
    refine ⟨t,ht,e t (by rw [u,abs_zero]; exact (pow_pos a.wp 3).le),?_⟩
    rw [f _ ht,nib,soar,a.spike_eq v,sub_self,zero_smul,map_zero]

end

/-!
# The mode-dependent window

We feed each label-mode along an orbit at times selected by a
smooth weight, looking for times with phase slope small on the fold
scale. The same weight will be used on the mixed extension.

The weight is normalized by the total along the orbit. We don't
need the total to be anywhere near constant or to have typical
size. Flat-exponential edges ensure it doesn't change price
through short variations. Steering ensures it's sufficiently
large. This gives analytic regularity of the reciprocal total on
the desired discs.
-/

open ZoomCalc Set TS
open scoped FastAdd

variable [Zoom]

namespace Lip

def e := K.exp 1
private theorem ok : ExpOK 1 := by simpa using ExpOK.real 1
theorem en : 0 ≤ e := K.exp_nonneg ok
theorem rate : Price 0 e := by
  rw [e,← map_one K.real,K.exp_real]
  exact .real _

variable {x y : K}

private theorem arg (h : K.flatGlue x ≠ 0) : 0 < x :=
  lt_of_not_ge fun l => h (K.flatGlue_zero l)

theorem glue (h : High 0 (x-y)) : K.flatGlue x ≤ e * K.flatGlue y := by
  by_cases z : K.flatGlue x = 0
  · rw [z]; exact mul_nonneg en (K.flatGlue_nonneg _)
  have a : Low 0 x := fun g => z (K.flatGlue_small g)
  have b : Low 0 y := fun g => a ((sub_add_cancel x y) ▸ h.add g)
  have p := arg z
  have q : 0 < y := by
    have l := h.abs_lt a
    rw [abs_of_pos p] at l
    karith [(abs_lt.mp l).2]
  have r : ExpOK (-y⁻¹) := ok.of_le (by karith [inv_pos.mpr q])
  rw [K.flatGlue_pos_case p,K.flatGlue_pos_case q,e,← K.exp_add ok r]
  apply K.exp_le_exp (ok.add r)
  have t := h.div (b.mul a)
  rw [← inv_sub_inv b.ne_zero a.ne_zero,zero_add,sub_zero] at t
  have u := t.abs_lt_mon
  rw [mon_zero] at u
  karith [(abs_lt.mp u).2]

def lip (x : K) := K.flatGlue (1+x) * K.flatGlue (1-x)

theorem nn (x) : 0 ≤ lip x := mul_nonneg (K.flatGlue_nonneg _) (K.flatGlue_nonneg _)

theorem bound (h : lip x ≠ 0) : |x| ≤ 1 := by
  have k := mul_ne_zero_iff.mp h
  exact abs_le.mpr ⟨by karith [arg k.1], by karith [arg k.2]⟩

theorem low (h : |x| ≤ 0.6) : Low 0 (lip x) := by
  have g : Low 0 (K.flatGlue (1/4)) := by
    rw [K.flatGlue_pos_case (by karith),
      show -(1/4 : K)⁻¹ = K.real (-4) by rw [map_neg,map_ofNat]; norm_num, K.exp_real]
    exact (ExactPrice.real (Real.exp_pos _).ne').low
  have l {y : K} (e : 1/4 ≤ y) : Low 0 (K.flatGlue y) :=
    g.of_abs_le ((abs_of_nonneg (K.flatGlue_nonneg _)).trans_le
      ((K.flatGlue_mono e).trans (le_abs_self _)))
  exact ((l (by karith [(abs_le.mp h).1])).mul
    (l (by karith [(abs_le.mp h).2]))).mono (by norm_num)

theorem near (h : High 0 (x-y)) : lip x ≤ (e*e) * lip y := by
  rw [lip,lip,mul_mul_mul_comm e]
  exact mul_le_mul (glue (by rw [add_sub_add_left_eq_sub]; exact h))
    (glue (by rw [sub_sub_sub_cancel_left,← neg_sub]; exact h.neg))
    (K.flatGlue_nonneg _) (mul_nonneg en (K.flatGlue_nonneg _))

variable {A R : Type} [Reps A R] {f : A → K}

theorem lift {S} (h : LiftsOn f S) : LiftsOn (fun x => lip (f x)) S :=
  ((LiftsOn.const 1).add h).flatGlue.mul ((LiftsOn.const 1).sub h).flatGlue

theorem OK [ArcTheory] [ElemTheory] {P} (h : Light P 0 f) :
    Star P 0 (fun x => lip (f x)) :=
  (((Light.const 1).add h).flatGlue le_rfl).mul (((Light.const 1).sub h).flatGlue le_rfl)

end Lip

open Lip
variable (a : Harps)

def slot (z : TS K) := a.elapsed z / 150
def lane (z : TS K) := z.2.1 2 / (a.w^2/2)
def tip (k : KV 3) (z : TS K) := mon a.halfRate * pairZ k (a.touch z)

def amp (k : KV 3) (z : TS K) := lip (a.slot z) * lip (a.lane z) * lip (a.tip k z)

def total (k : KV 3) (z : TS K) := ∫ᶻ t, a.amp k (a.soar z t) ∂a.watch

def floorZ := mon (2*a.ρ)

def gainZ (k : KV 3) (z : TS K) := (max a.floorZ (a.total k z))⁻¹

def weight (k : KV 3) (z : TS K) := a.amp k z * a.gainZ k (a.anchor z)

variable {z : TS K} {k : KV 3}

theorem width_pos : 0 < a.w^2/2 := div_pos (pow_pos a.wp 2) (by karith)

theorem nonneg (k z) : 0 ≤ a.amp k z :=
  mul_nonneg (mul_nonneg (nn _) (nn _)) (nn _)

theorem amp_bound (h : a.amp k z ≠ 0) :
    |a.elapsed z| ≤ 150 ∧ |z.2.1 2| ≤ a.w^2/2 ∧ |a.tip k z| ≤ 1 := by
  rw [amp,mul_ne_zero_iff,mul_ne_zero_iff] at h
  refine ⟨?_,?_,Lip.bound h.2⟩
  · have l := Lip.bound h.1.1
    have p : 0 < (150:K) := by karith
    rwa [slot,abs_div,abs_of_pos p,div_le_one p] at l
  · have l := Lip.bound h.1.2
    rwa [lane,abs_div,abs_of_pos a.width_pos,div_le_one a.width_pos] at l

abbrev stagePad := (Mesh.disc a.halfRate a.scene).pad

section

private theorem ratio {A R : Type} [Reps A R] {P} {f : A → K}
    (h : Light P 0 f) {d} (l : Low 0 d) : Light P 0 (fun x => f x/d) :=
  ⟨h.lift.div (.const _) (fun _ _ => l.ne_zero),
    fun g => by simp only [div_eq_mul_inv]; exact (h.arc g).mul (.const _),
    fun g _ ht => by rw [← sub_div]; exact ((h.change g ht).div l).mono (by norm_num)⟩

theorem slot_ok : Light a.stagePad 0 a.slot :=
  ratio ((Light.id.fst.mono a.half_pos.le).sub (.const _)) (low_coin (by karith))

theorem lane_ok : Light a.stagePad 0 a.lane :=
  ratio ((Light.id.snd.fst.apply 2).mono a.half_pos.le)
    (((a.longevity.pow 2).low.div (Price.ofNat 2) (by norm_num)).mono (by norm_num))

variable [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory]

theorem tip_ok (hk : Price (-a.ρ) k) : Light a.stagePad 0 (a.tip k) :=
  let h := a.touch_ok a.half_base
  ⟨(LiftsOn.const _).mul ((LiftsOn.const _).pairZ h.lift),
    fun g => (Arc.const _).mul ((h.arc g).linear (pairZLinear k)),
    fun g _ ht => by
      rw [tip,tip,← mul_sub,← pairZ_sub_right]
      exact ((Price.mon _).mul_high (hk.pairZ_high (h.change g ht))).mono
        (by unfold halfRate; rarith)⟩

theorem amp_ok (hk : Price (-a.ρ) k) : Star a.stagePad 0 (a.amp k) :=
  ((OK a.slot_ok).mul (OK a.lane_ok)).mul (OK (a.tip_ok hk))

def factor := ((Lip.e*Lip.e)*(Lip.e*Lip.e))*(Lip.e*Lip.e)

omit [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory] in
theorem factor_price : Price 0 factor :=
  let h := Lip.rate.mul Lip.rate
  ((h.mul h).mul h).mono (by norm_num)

omit [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory] in
theorem factor_nn : 0 ≤ factor :=
  let h := mul_nonneg en en
  mul_nonneg (mul_nonneg h h) h

theorem variation_amp (hk : Price (-a.ρ) k) (hz : z ∈ a.scene)
    {y} (hy : y ∈ disc a.halfRate z) :
    a.amp k y ≤ factor * a.amp k z := by
  have c := a.scene_cozy a.half_base
  have n (x) := mul_nonneg (mul_nonneg en en) (nn x)
  have p := mul_le_mul (Lip.near (a.slot_ok.high c hz hy)) (Lip.near (a.lane_ok.high c hz hy))
    (nn _) (n _)
  have t := mul_le_mul p (Lip.near ((a.tip_ok hk).high c hz hy)) (nn _) (mul_nonneg (n _) (n _))
  refine t.trans ?_
  unfold amp factor
  karith

variable {A R : Type} [Reps A R] {S : Set A} {m : A → TS K} {n : A → KV 3}

theorem amp_lift (hm : LiftsOn m S) (hs : MapsTo m S a.scene) (hn : LiftsOn n S) :
    LiftsOn (fun x => a.amp (n x) (m x)) S :=
  ((Lip.lift (a.slot_ok.lift.comp hm hs)).mul (Lip.lift (a.lane_ok.lift.comp hm hs))).mul
    (Lip.lift ((LiftsOn.const _).mul (hn.pairZ ((a.touch_ok a.half_base).lift.comp hm hs))))

abbrev cues := {z | a.Cue z}

theorem soaring_lift {t : A → K} (hm : LiftsOn m S) (hs : MapsTo m S a.cues)
    (ht : LiftsOn t S) (hh : MapsTo t S hours) (hn : LiftsOn n S) :
    LiftsOn (fun x => a.amp (n x) (a.soar (m x) (t x))) S :=
  a.amp_lift ((a.soar_ok a.half_base).lift.comp (hm.pair ht)
    (fun _ hx => ⟨(hs hx).deep,hh hx⟩)) (fun _ hx => a.soaring (hs hx) (hh hx)) hn

omit [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory] in
theorem watch_hours : a.watch.set ⊆ hours := a.watch_set.subset.trans a.span_hours

theorem amp_path (hz : a.Cue z) (k) :
    LiftsOn (fun t => a.amp k (a.soar z t)) hours :=
  a.soaring_lift (.const _) (fun _ _ => hz) .id (fun _ ht => ht) (.const _)

theorem total_lift (hm : LiftsOn m S) (hs : MapsTo m S a.cues) (hn : LiftsOn n S) :
    LiftsOn (fun x => a.total (n x) (m x)) S :=
  LiftsOn.integralZ_finite (a.soaring_lift
    (hm.comp LiftsOn.id.fst (fun _ hx => hx.1)) (fun _ hx => hs hx.1)
    LiftsOn.id.snd (fun _ hx => a.watch_hours hx.2)
    (hn.comp LiftsOn.id.fst (fun _ hx => hx.1)))

theorem gain_lift (hm : LiftsOn m S) (hs : MapsTo m S a.cues) (hn : LiftsOn n S) :
    LiftsOn (fun x => a.gainZ (n x) (m x)) S :=
  ((LiftsOn.const _).max (a.total_lift hm hs hn)).inv fun _ _ =>
    (lt_of_lt_of_le (mon_pos _) (le_max_left ..)).ne'

end

/-! ## Total weight on an orbit -/

section
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory]
variable (hk : Price (-a.ρ) k) (hz : a.Cue z)
include hk hz

theorem variations {t} (ht : t ∈ hours)
    {y} (hy : y ∈ disc a.halfRate z) {u} (hu : u ∈ disc a.halfRate t) :
    a.amp k (a.soar y u) ≤ factor * a.amp k (a.soar z t) :=
  a.variation_amp hk (a.soaring hz ht) (mem_disc.mpr
    ((a.soar_ok a.half_base).high
      (cozy_product (a.look (e:=7) (by norm_num) a.half_base).cozy
        (Mesh.cozy_disc fun _ => near_hours a.half_pos.le)) ⟨hz.deep,ht⟩
      (x:=(z,t)) (y:=(y,u)) (mem_disc.mpr ((mem_disc.mp hy).pair (mem_disc.mp hu)))))

theorem total_variation {y} (hy : a.Cue y) (g : y ∈ disc a.halfRate z) :
    a.total k y ≤ factor * a.total k z := by
  rw [total,total,← integralZ_const_mul]
  refine integralZ_mono_finite ?_ ((a.amp_path hy k).mono a.watch_hours)
    ((LiftsOn.const _).mul ((a.amp_path hz k).mono a.watch_hours))
    (fun _ ht => a.variations hk hz (a.watch_hours ht) g mem_disc_self)
  rw [watch,boxZ_mass,Cart.content_k,half]
  karith [a.large]

omit hk in
theorem peak (k) : ∃ t ∈ laps, Low 0 (a.amp k (a.soar z t)) := by
  obtain ⟨t,h,x,e⟩ := a.steer hz (pairZLinear k)
  change pairZ k _ = 0 at e
  have b : |a.slot (a.soar z t)| ≤ 0.6 := by
    rw [slot,a.elapsed_soar hz]
    exact abs_le.mpr ⟨by karith [h.1], by karith [h.2]⟩
  have l : |a.lane (a.soar z t)| ≤ 0.6 := by
    rw [lane,abs_div,abs_of_pos a.width_pos,div_le_iff₀ a.width_pos]
    karith [x,a.wisps (show 2 < 3 by decide),sq_nonneg a.w]
  have j : |a.tip k (a.soar z t)| ≤ 0.6 := by rw [tip,e,mul_zero,abs_zero]; karith
  exact ⟨_,h,(((low b).mul (low l)).mul (low j)).mono (by norm_num)⟩

omit hk hz [ArcTheory] [ElemTheory] in
private theorem reserve {f : K → K} (p : ∀ t, 0 ≤ f t) (g : LiftsOn f hours)
    {x y c} (hx : x ∈ a.span) (hy : y ∈ a.span) (l : x ≤ y)
    (e : ∀ t ∈ Icc x y, c ≤ f t) :
    (y-x) * c ≤ integralZ a.watch f := by
  have s {u v : K} (m : u ∈ a.span) (n : v ∈ a.span) : uIcc u v ⊆ hours :=
    interval_hours (a.span_hours m) (a.span_hours n)
  have o {u v} (m : u ∈ a.span) (n : v ∈ a.span) :
      LiftsOn f (boxZ u v).set := by rw [boxZ_set_k]; exact g.mono (s m n)
  have j {u v : K} (l : u ≤ v) : 0 ≤ (boxZ u v).mass := by
    rw [boxZ_mass,Cart.content_k]
    exact sub_nonneg.mpr l
  have k {u v} (m : u ∈ a.span) (n : v ∈ a.span) (l : u ≤ v) :
      0 ≤ integralZ (boxZ u v) f :=
    (integralZ_zero _).symm.trans_le (integralZ_mono_finite (j l) (.const _) (o m n)
      (fun t _ => p t))
  have w := integralZ_mono_finite (j l) (.const c) (o hx hy)
    (by rw [boxZ_set_k,uIcc_of_le l]; exact e)
  rw [integralZ_const,boxZ_mass,Cart.content_k,smul_eq_mul] at w
  have m : -a.half ∈ a.span := ⟨le_rfl,hx.1.trans hx.2⟩
  have n : a.half ∈ a.span := ⟨m.2,le_rfl⟩
  rw [watch,← boxZ_add_k (g.mono (union_subset (s m hx) (s hx n))),
      ← boxZ_add_k (g.mono (union_subset (s hx hy) (s hy n)))]
  exact le_add_of_nonneg_of_le (k m hx hx.1) (le_add_of_le_of_nonneg w (k hy n hy.2))

theorem plenty : Low a.ρ (a.total k z) ∧ 0 ≤ a.total k z := by
  obtain ⟨t,h,e⟩ := a.peak hz k
  have b := mon_pos a.ρ
  have n := ((Price.mon _).high a.live).abs_lt_mon
  rw [mon_zero,abs_of_pos b] at n
  have g : t ∈ a.span := by
    unfold span half
    exact ⟨by karith [a.large,h.1],by karith [a.large,h.2]⟩
  have l : t ≤ t+mon a.ρ := le_add_of_nonneg_right b.le
  have m : t+mon a.ρ ∈ a.span :=
    ⟨g.1.trans l, by unfold half; karith [a.large,n,h.2]⟩
  have w (u) (r : u ∈ Icc t (t+mon a.ρ)) :
      a.amp k (a.soar z t) ≤ factor * a.amp k (a.soar z u) := by
    refine a.variations hk hz (a.span_hours ⟨g.1.trans r.1,r.2.trans m.2⟩) mem_disc_self
      (mem_disc.mpr (((Price.mon a.ρ).of_abs_le ?_).high ?_))
    · rw [abs_of_pos b,abs_of_nonpos (sub_nonpos.mpr r.1)]
      karith [r.2]
    · unfold halfRate; rarith [a.live]

  have j := a.reserve (fun _ => mul_nonneg factor_nn (a.nonneg ..))
    ((LiftsOn.const _).mul (a.amp_path hz k)) g m l w
  rw [add_sub_cancel_left,integralZ_const_mul] at j
  change _ ≤ factor * a.total k z at j
  have p := (a.nonneg k (a.soar z t)).lt_of_ne (Ne.symm e.ne_zero)
  refine ⟨fun v => ?_, (pos_of_mul_pos_right ((mul_pos b p).trans_le j) factor_nn).le⟩
  have k := ((ExactPrice.mon _).low.mul e).of_abs_le
    ((abs_of_pos (mul_pos b p)).trans_le (j.trans (le_abs_self _)))
  exact k ((factor_price.mul_high v).mono (by rarith))

theorem gain_eq : a.gainZ k z = (a.total k z)⁻¹ := by
  obtain ⟨c,d⟩ := a.plenty hk hz
  rw [gainZ,max_eq_right]
  exact le_trans (le_abs_self _)
    ((((Price.mon (2*a.ρ)).high (by rarith [a.live])).abs_lt c).le.trans_eq (abs_of_nonneg d))

end

abbrev spool := (Mesh.disc a.halfRate a.cues).pad

section
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory]

theorem gain_ok (hk : Price (-a.ρ) k) : Fringe a.spool (-a.ρ) (a.gainZ k) := by
  refine ⟨a.gain_lift .id (fun _ h => h) (.const k),?_,?_⟩
  · intro z hz; rw [a.gain_eq hk hz]; exact (a.plenty hk hz).1.inv
  · intro f hf
    have c : Arc (fun t => a.total k (f t)) := by
      refine arc_integralZ_finite (fun u hu => ?_) (fun t ht =>
        (a.amp_path (hf.maps ht) k).mono a.watch_hours)
      let p : a.spool.Map (a.flight a.halfRate) (fun z => (z,u)) :=
        (Light.id.pair (.const u)).map (fun _ hz => ⟨hz.deep,a.watch_hours hu⟩)
      exact (a.amp_ok hk).arc ((((a.soar_ok a.half_base).comp p).map
        (fun _ hz => a.soaring hz (a.watch_hours hu))).path hf)
    let g := hf.maps zero_mem_delta
    obtain ⟨p,b⟩ := exists_exact (a.plenty hk g).1.ne_zero
    refine (c.inv (fun t ht => ?_) b.low).congr (fun t ht => (a.gain_eq hk (hf.maps ht)).symm)
    exact (((factor_price.mul b.price).mono (by rarith)).of_le (a.plenty hk (hf.maps ht)).2
      (a.total_variation hk g (hf.maps ht) (hf.plot.2 ht)))

end

/-! ## The mixed weight -/

/-- Scene points through which we compute the reciprocal denominator. -/
def stageDoor := {z | z ∈ a.scene ∧ a.Cue (a.anchor z)}

abbrev roomPad := (Mesh.disc a.halfRate a.stageDoor).pad

section
variable [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory]

theorem weight_lift {A R : Type} [Reps A R] {S : Set A} {m : A → TS K} {n : A → KV 3}
    (hm : LiftsOn m S) (hs : MapsTo m S a.stageDoor) (hn : LiftsOn n S) :
    LiftsOn (fun x => a.weight (n x) (m x)) S :=
  (a.amp_lift hm (fun _ hx => (hs hx).1) hn).mul
    (a.gain_lift ((a.anchor_ok a.half_base).lift.comp hm (fun _ hx => (hs hx).1))
      (fun _ hx => (hs hx).2) hn)

omit [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory] in
theorem inclusion : a.roomPad.Map a.stagePad (fun z => z) :=
  Light.id.map (fun _ hz => hz.1)

theorem weight_ok (hk : Price (-a.ρ) k) : Fringe a.roomPad (-a.ρ) (a.weight k) :=
  (((a.amp_ok hk).fringe.comp a.inclusion).mul
    ((a.gain_ok hk).comp (((a.anchor_ok a.half_base).toLight.comp a.inclusion).map
      (fun _ hz => hz.2)))).mono (zero_add _).ge

theorem weight_integral (hk : Price (-a.ρ) k) (hz : a.Cue z) :
    ∫ᶻ t, a.weight k (a.soar z t) ∂a.watch = 1 := by
  simp only [weight,a.anchor_soar hz,a.gain_eq hk hz]
  rw [integralZ_mul_const]
  exact mul_inv_cancel₀ (a.plenty hk hz).1.ne_zero

omit [ElemTheory] in
theorem through (hz : a.Cue z) {t} (ht : t ∈ hours) :
    a.soar z t ∈ a.stageDoor :=
  ⟨a.soaring hz ht,by rw [a.anchor_soar hz]; exact hz⟩

variable {φ : K} (h : Slides (2*K.pi) φ)
include h

theorem amp_lon (hz : z ∈ a.scene) (k) :
    a.amp k (z+slide 0 φ) = a.amp k z := by
  simp only [amp,lane,slot,tip,a.elapsed_lon,a.touch_lon h hz,
    show (z+slide 0 φ).2.1 2 = z.2.1 2 from add_zero _]

theorem total_lon (hz : a.Cue z) (g : a.Cue (z+slide 0 φ)) (k) :
    a.total k (z+slide 0 φ) = a.total k z :=
  integralZ_congr' fun t ht => by
    rw [a.soar_lon h hz.deep g.deep,a.amp_lon h (a.soaring hz (a.watch_hours ht))]

theorem weight_lon (hz : z ∈ a.stageDoor) (g : z+slide 0 φ ∈ a.stageDoor) (k) :
    a.weight k (z+slide 0 φ) = a.weight k z := by
  have e := g.2
  rw [a.anchor_lon h] at e
  simp only [weight,gainZ,a.anchor_lon h,a.amp_lon h hz.1,a.total_lon h hz.2 e]

end

theorem cue_of (hz : z.Crown) (f : z.foot = z) (p : z.2.2 0 = -1)
    (b : 0.0583 ≤ z.c) (t : z.1 = a.t₀) : a.Cue z := by
  have g : -z.2.2 0 = 1 := by rw [p,neg_neg]
  refine ⟨⟨hz,.of_le (by karith [g]),.of_le (by karith [g]),.of_le (by karith [b]),
    ?_,?_⟩,f,t,p⟩
  · rw [← f,Booth.rSlot_foot,abs_zero]; exact .of_le (by rw [Booth.Span.rad]; karith)
  · rw [← f,Booth.pSlot_foot,abs_zero]; exact .of_le (by karith)

theorem probe_door [ArcTheory] {x q} (hx : x ∈ a.perch) (hq : q ∈ Morse.Q) :
    probe x q ∈ a.stageDoor := by
  have e := a.probe_flat hx hq
  have h := a.deflect e
  refine ⟨⟨e,hx.1⟩, a.cue_of (a.anchored e) (foot_foot _) rfl ?_ ?_⟩
  · change 0.0583 ≤ (a.flow _ (a.ξ (probe x q))).c
    rw [a.flow_c h.crown]
    karith [(abs_le.mp h.c).1,a.probe_c hx hq]
  · change x.1+ -(x.1-a.t₀) = _
    karith

/-! ## The mode

Take the phase from the mixed pen, weighted by the control window.
The slope cutoff allows us to evaluate it through half-cost discs
vertically, as required by fold interpolation. Use one secant;
the cutoff persists (with room) over this scale.
-/

def phase (k : KV 3) (z : TS K) := pairZ k (a.pen z)
def mode (k : KV 3) (z : TS K) : KC := a.weight k z • KC.phase (a.phase k z)

abbrev row := a.loftLine a.halfRate

theorem half_le : a.halfRate ≤ a.ρ := by unfold halfRate; rarith [a.live]

variable {x y : Place} {p q : K}

private theorem close {r : ℝ} (hy : High r (y-x)) (hq : High r (q-p)) :
    probe y q ∈ disc r (probe x p) :=
  let z (s : K) : High r (s-s) := by rw [sub_self]; exact .zero
  let h : High r (vec3 (-1) 0 q - vec3 (-1) 0 p) := high_pi_iff.mpr (three (z _) (z _) hq)
  mem_disc.mpr (hy.fst.pair (hy.snd.pair h))

private theorem perch_wheel (hx : x ∈ a.perch) (φ) : wheel x φ ∈ a.perch :=
  ⟨hx.1,by rw [wheel_r]; exact hx.2.1, by rw [wheel_y]; exact hx.2.2⟩

variable [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory]

omit [IntegrationTheory] [GenericTheory] [ElemTheory] in
theorem probe_map : a.row.Map a.roomPad (Function.uncurry probe) :=
  (a.light_probe a.half_le).map (fun _ hz => a.probe_door hz.1 hz.2)

private theorem edge (hx : x ∈ a.perch) (k) :
    Morse.Step (fun q => a.phase k (probe x q)) (fun q => pairZ k (a.touch (probe x q))) :=
  let f := a.pen_ok a.base
  let l : LiftsOn (probe x) Morse.Q :=
    (a.light_probe a.half_le).lift.comp ((LiftsOn.const _).pair .id) (fun _ h => ⟨hx,h⟩)
  let m : MapsTo (probe x) Morse.Q a.scene := fun _ h => (a.probe_door hx h).1
  ⟨(f.lift.comp l m).linear (pairZLinear k),
    ((a.touch_ok a.base).lift.comp l m).linear (pairZLinear k),
    fun h => ((probe_slope _ _).comp (f.quiet (m h)).hol).linear (pairZLinear k)⟩

theorem walk (hk : Price (-a.ρ) k) (hx : x ∈ a.perch) (hp : p ∈ Morse.Q)
    (pos : a.amp k (probe x p) ≠ 0)
    (hy : High a.ρ (y-x)) (hq : High a.halfRate (q-p)) :
    Price 0 (a.phase k (probe y q) - a.phase k (probe x p)) := by
  have g := (Morse.cozyQ a.half_pos.le).sub hp (mem_disc.mpr hq)
  rw [← sub_add_sub_cancel _ (a.phase k (probe x q))]
  refine Price.add ?_ ?_
  · rw [phase,phase,← pairZ_sub_right]
    have h := (a.pen_ok a.base).high (a.scene_cozy a.base) (a.probe_door hx g).1
      (close hy (q:=q) (by rw [sub_self]; exact .zero))
    exact (hk.pairZ_high h).price.mono (by rarith)
  obtain ⟨r,hr,e⟩ := (a.edge hx k).sample hp g
  rw [(a.edge hx k).sub hp g,e]
  have n : High a.halfRate (r-p) := hq.of_abs_le (by
    rcases mem_uIcc.mp hr with l|l
    · rw [abs_of_nonneg (sub_nonneg.mpr l.1)]
      karith [l.2,le_abs_self (q-p)]
    · rw [abs_of_nonpos (sub_nonpos.mpr l.2)]
      karith [l.1,neg_le_abs (q-p)])
  have m := ((a.tip_ok hk).high (a.scene_cozy a.half_base) (a.probe_door hx hp).1
    (close (y:=x) (by rw [sub_self]; exact .zero) n)).price.bring
      (Price.one.of_abs_le ((a.amp_bound pos).2.2.trans (le_abs_self _)))
  unfold tip at m
  have b := m.div (ExactPrice.mon a.halfRate).low
  rw [mul_div_cancel_left₀ _ (mon_pos _).ne'] at b
  exact (hq.price.mul b).mono (by rarith)

omit [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory] in
theorem mode_support (h : a.mode k z ≠ 0) : a.amp k z ≠ 0 :=
  fun e => h (by rw [mode,weight,e,zero_mul,zero_smul])

theorem mode_lift {A R : Type} [Reps A R] {S : Set A} {m : A → TS K} {n : A → KV 3}
    (hm : LiftsOn m S) (hs : MapsTo m S a.stageDoor) (hn : LiftsOn n S) :
    LiftsOn (fun x => a.mode (n x) (m x)) S :=
  (a.weight_lift hm hs hn).smul
    (hn.pairZ ((a.pen_ok a.base).lift.comp hm (fun _ hx => (hs hx).1))).phase

theorem mode_ok (hk : Price (-a.ρ) k) :
    Fringe a.row (-a.ρ) (fun z => a.mode k (probe z.1 z.2)) := by
  let w := (a.weight_ok hk).comp a.probe_map
  refine ⟨a.mode_lift (a.light_probe a.half_le).lift
      (fun _ h => a.probe_door h.1 h.2) (.const k), ?_, ?_⟩
  · intro z hz; exact ((w.price hz).smul (Price.phase _)).mono (by rarith)
  intro g h
  have o := h.maps zero_mem_delta
  let v := a.inclusion.path (a.probe_map.path h)
  by_cases e : a.amp k (probe (g 0).1 (g 0).2) = 0
  · refine (Arc.const 0).congr (fun t ht => ?_)
    have m := a.variation_amp hk (a.probe_door o.1 o.2).1 (v.plot.2 ht)
    rw [e,mul_zero] at m
    exact (not_ne_iff.mp (mt (a.mode_support) (not_not.mpr (le_antisymm m (a.nonneg ..))))).symm
  exact (w.arc h).smul
    ((((a.pen_ok a.half_base).arc v).linear (pairZLinear k)).phase
      (fun t ht => a.walk hk o.1 o.2 e (mem_disc.mp (h.plot.1.2 ht))
        (mem_disc.mp (h.plot.2.2 ht))))

omit [ArcTheory] [IntegrationTheory] [GenericTheory] [ElemTheory] in
theorem mode_eq (k z) : a.mode k z = a.weight k z • waveZ k (lap⁻¹ • a.pen z) := by
  rw [mode,phase,waveZ,KC.wave,pairZ_smul_right,
    show 2*K.pi = lap from rfl,mul_inv_cancel_left₀ lap_pos.ne']

theorem mode_lon (hx : x ∈ a.perch) (hq : q ∈ Morse.Q)
    (hk : CartInt k) {φ} (h : Slides (2*K.pi) φ) :
    a.mode k (probe x q + slide 0 φ) = a.mode k (probe x q) := by
  have e := a.probe_door hx hq
  have g := a.probe_door (a.perch_wheel hx φ) hq
  rw [probe_wheel] at g
  have m : CartInt (lap⁻¹ • vec3 φ 0 0) := by
    obtain ⟨n,l,f⟩ := h
    have b : IntK (lap⁻¹*φ) := by
      rw [show φ = lap*n by unfold lap; karith [f], inv_mul_cancel_left₀ lap_pos.ne']
      exact l
    have c : IntK (lap⁻¹*0) := by rw [mul_zero]; exact .zero
    have t : ∀ i, IntK (lap⁻¹ * vec3 φ 0 0 i) := three b c c
    exact fun i => t i.1
  rw [mode_eq,mode_eq,a.weight_lon h e g,a.pen_lon h e.1,smul_add,waveZ_add_right,
    hk.waveZ_eq_one m,mul_one]

theorem mode_integral (hz : a.Cue z) (hk : Price (-a.ρ) k) :
    ∫ᶻ t, a.mode k (a.soar z t) ∂a.watch = waveZ k (lap⁻¹ • label z) := by
  simp only [mode_eq,a.pen_soar hz]
  rw [integralZ_smul_const,a.weight_integral hk hz,one_smul]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Tor.Harps
