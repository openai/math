module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher.Portrait
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastReprise
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Weft.Pattern.Paid

/-!
# Building a wing

Here is the `Half` builder, for a single snapshot of the wall pencil.
Palette and launch/trajectory formulas as already developed.
For window positions, we clip into an extended chart, to have
a secure global formula.

* We also build on the raw side, using rendered rides.
* Here we handle the clipping, deck duplication, phase consistency
  and motion/time comparisons.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KGrow
open ZoomCalc Geod DSL Ops Weft Filter
open scoped Matrix
open ZoomCalc.Cart (size)
open scoped Grease

/-! ## Clipping -/

namespace Mold
variable {A : Type} [Field A] [Ops A] (f : Mold A)

def flap (x : A) : A :=
  rise (200*(x-0.05)) * rise (200*(1.15-x))

def saddle (x : A) : A :=
  let u := x / f.r.p
  f.r.p * (0.6 + flap u * (u-0.6))

def clip (b : Param A) : Param A :=
  (![b.1 0, f.saddle (b.1 1), b.1 2], Rig.clock 1.160 b.2 * b.2)

def panel (a : Coord A) : Param A := f.clip (f.r.parse a)

/-! ## Pattern frame and builder -/

def knitting (circ ratio mesh : A) : Knitting A where
  frame := Matrix.diagonal ![circ⁻¹,1,(circ * f.r.ℓ * f.r.s)⁻¹]
  mask := ![ratio*f.C*circ,0,0]
  mesh := mesh

end Mold

structure Wick (A : Type) where
  tau : A
  net : Pattern A

namespace Mold
variable {A : Type} [Field A] [Ops A] (f : Mold A)

def blank (w : Wick A) (Z : Coord A → Pt A)
    (lot : Bool → A → A) (circ : A) : Blank A where
  win := {
    pos := fun a => Z (f.r.encode (f.panel a))
    tag := fun j a => f.r.label a * lot (Rig.tagSide j) (a.1 0 / circ)
    origin := 0
    tau := w.tau
  }
  guide := f.guide
  fringe := f.fringe
  tau := w.tau
  port := f.r.p^8
  ink := f.r.ink
  light := f.r.light
  shine := f.r.shine
  canvas := f.r.canvas
  hinge := f.r.hinge
  plus := f.r.plus
  minus := f.r.minus
  flag := f.r.flag
  knit := w.net.knit
  fine := w.net.fine
  q := fun _ => maskQ
  p := fun _ => maskP
  mark := fun _ => f.r.mark
  haze := fun _ => f.r.haze

def half [Zoom] (f : Mold K) (w : Wick K) : Half K :=
  (f.blank w f.guide.Z Turn.val (2*K.pi)).fly

def halfRaw (f : Mold ℝ) (w : Wick ℝ) : Half ℝ :=
  (f.blank w (Raw.Z w.tau f.guide) Turn.raw (2*Real.pi)).flyRaw

def extract (q : Pt A) : State A :=
  let v : Vec A := fun i => q i.succ
  let r := sqrt (v ⬝ᵥ v)
  let n := r⁻¹ • v
  (f.β * q 0, if f.r.south then ![n 0,-n 1,-n 2] else n, (r-3)/f.r.s)

def raw (f : Mold ℝ) (τ : ℝ) : Course ℝ :=
  fun b => f.extract (Raw.Z τ f.guide (f.r.encode b))

end Mold

/-! ## Clipping properties -/

variable [Zoom]

def Court (p : K) (b : Param K) : Prop :=
  b.1 1 ∈ Set.Icc (0.05*p) (1.15*p) ∧ |b.2| ≤ 1.162

theorem Court.inner {p} {b} (h : Court p b) (hp : 0 < p) : b ∈ field p :=
  ⟨⟨by linarith only [hp,h.1.1], by linarith only [hp,h.1.2]⟩,h.2.trans_lt (by norm_num)⟩

namespace Mold
variable {f : Mold K}

theorem extract_eq : f.extract = f.observe := rfl

open Rig (rise_in rise_out rise_range mul_unit clock)

theorem saddle_range (hp : 0 < f.r.p) (x) :
    f.saddle x ∈ Set.Icc (0.05*f.r.p) (1.15*f.r.p) := by
  suffices m : ∀ u : K, 0.6 + flap u * (u-0.6) ∈ Set.Icc 0.05 1.15 by
    rw [saddle,mul_comm f.r.p]
    exact ⟨mul_le_mul_of_nonneg_right (m _).1 hp.le,mul_le_mul_of_nonneg_right (m _).2 hp.le⟩
  intro u
  have h : flap u ∈ Set.Icc 0 1 := mul_unit (rise_range _) (rise_range _)
  rcases h.1.eq_or_lt with e|e
  · rw [←e]; norm_num [Set.mem_Icc]
  have a : 0.05 ≤ u := by
    linarith only [rise_out (pos_of_mul_pos_left e (rise_range _).1)]
  have b : u ≤ 1.15 := by
    linarith only [rise_out (pos_of_mul_pos_right e (rise_range _).1)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left a h.1,h.2]
  · linarith only [mul_le_mul_of_nonneg_left b h.1,h.2]

theorem saddle_same (hp : 0 < f.r.p) {x}
    (h : x ∈ Set.Ioo (0.055*f.r.p) (1.145*f.r.p)) : f.saddle x = x := by
  have l := (lt_div_iff₀ hp).mpr h.1
  have u := (div_lt_iff₀ hp).mpr h.2
  dsimp only [saddle,flap]
  rw [rise_in (by linarith only [l]), rise_in (by linarith only [u]), one_mul,one_mul,
    add_sub_cancel,mul_div_cancel₀ _ hp.ne']

theorem clip_court (hp : 0 < f.r.p) (b) : Court f.r.p (f.clip b) := by
  refine ⟨saddle_range hp _,?_⟩
  change |clock _ _ * _| ≤ _
  obtain ⟨l,r⟩ := Rig.clock_range 1.160 b.2
  rcases l.eq_or_lt with e|e
  · rw [←e]; norm_num
  rw [abs_mul,abs_of_nonneg l]
  exact (mul_le_of_le_one_left (abs_nonneg _) r).trans
    ((Rig.clock_clear (by norm_num) e).trans (by norm_num))

theorem panel_court (hp : 0 < f.r.p) (a) : Court f.r.p (f.panel a) := clip_court hp _

theorem panel_field (hp : 0 < f.r.p) (a) : f.panel a ∈ field f.r.p :=
  (panel_court hp a).inner hp

theorem clip_same {b} (p : 0 < f.r.p)
    (l : b.1 1 ∈ Set.Ioo (0.055*f.r.p) (1.145*f.r.p)) (t : |b.2| ≤ 1.160) :
    f.clip b = b := by
  rw [clip,saddle_same p l,Rig.clock_eq t,one_mul]
  refine Prod.ext ?_ rfl
  funext i; fin_cases i <;> rfl

theorem clip_sheet [ArcTheory] {b} (p : 0 < f.r.p) (e : b ∈ Course.sheet f.r.p) :
    ∀ᶠ y in nhdsZ b, f.clip y = y := by
  have i := HolAt.id (x:=b)
  have l : b.1 1 ∈ Set.Ioo (0.055*f.r.p) (1.145*f.r.p) :=
    ⟨by linarith only [p,e.1.1],by linarith only [p,e.1.2]⟩
  have t : |b.2| < 1.160 := e.2.trans_lt (by norm_num)
  exact (((i.fst.apply 1).contAtZ.tendsto.eventually (room l)).and
    (i.snd.contAtZ.tendsto.eventually (room (abs_lt.mp t)))).mono
      fun _ h => clip_same p h.1 (abs_lt.mpr h.2).le

theorem window [ArcTheory] {b} (r : f.r.OK) (e : b ∈ Course.sheet f.r.p)
    (k : HolAt f.r.parse (f.r.encode b)) (w) :
    (f.half w).win.pos =ᶠ[nhdsZ (f.r.encode b)] f.guide.Z := by
  have h := k.contAtZ.tendsto
  rw [r.parse_encode] at h
  refine (h.eventually (clip_sheet r.p_pos e)).mono fun a m => ?_
  change f.guide.Z _ = _
  rw [panel,m,r.encode_parse]

end Mold

/-! ## Integral periods -/

local notation "π₂" => 2 * K.pi

structure Snapped (f : Mold K) (w : Wick K) (ratio mesh : K) : Prop where
  rig : f.r.OK
  pitch : IntK (1 / (sqrt 27 * f.r.ℓ))
  tile : IntK (f.r.k * (π₂ * f.r.ℓ) / w.tau)
  mask : Laces w.net (f.knitting π₂ ratio mesh)

namespace Snapped
variable {f : Mold K} {w : Wick K} {ratio mesh t a : K}
  (r : Snapped f w ratio mesh)
  (ht : IntK (t / (2*K.pi))) (ha : IntK (a / (2*K.pi)))

private theorem pi_ne : π₂ ≠ 0 := mul_ne_zero (by norm_num) K.pi_pos.ne'

include r

private theorem pitch_ne : f.r.ℓ ≠ 0 :=
  ((mul_pos (by norm_num : (0:K)<0.009) r.rig.p_pos).trans_le r.rig.pitch.1).ne'

include ht ha

theorem integer : IntK (f.r.form ![a,0,t] / (π₂ * f.r.ℓ)) := by
  have s : IntK (f.r.copy.sign) := by
    cases f.r.copy
    · exact .one
    · exact IntK.one.neg
  have k := (ht.mul r.pitch).add (s.mul ha)
  change IntK ((_ + _) / _)
  rw [add_div]
  have e : f.r.copy.sign * f.r.ℓ * a / (π₂ * f.r.ℓ)
      = f.r.copy.sign * (a / π₂) := by field_simp [r.pitch_ne]
  simp only [Matrix.cons_val,e]
  convert k using 2
  ring

theorem theta : IntK (f.r.tile (f.r.step a t) / w.tau) := by
  rw [Rig.step,r.rig.tile_pack]
  have h := r.tile.mul (r.integer ht ha)
  have n := mul_ne_zero pi_ne r.pitch_ne
  rwa [div_mul_eq_mul_div,mul_assoc,mul_div_cancel₀ _ n] at h

theorem frame (j) : IntK (((f.knitting π₂ ratio mesh).frame *ᵥ f.r.step a t) j) := by
  rw [Mold.knitting]
  dsimp only
  rw [Matrix.mulVec_diagonal]
  fin_cases j
  · change IntK (_⁻¹ * a)
    rwa [←div_eq_inv_mul]
  · change IntK (1*0)
    simp
  · change IntK (_⁻¹ * (_ * _))
    rw [←div_eq_inv_mul,mul_comm f.r.s, mul_div_mul_right _ _ r.rig.s_pos.ne']
    exact r.integer ht ha

omit r ht ha in
theorem mask_formula (ratio mesh) (l : Launch K) :
    let n := f.knitting π₂ ratio mesh
    n.mask ⬝ᵥ (n.frame *ᵥ l) = ratio * f.fringe.base l := by
  simp [Mold.knitting,dotProduct,Fin.sum_univ_three,Mold.fringe,Matrix.mulVec_diagonal]
  field_simp [K.pi_pos.ne']

end Snapped

/-! ## Motion and reprise -/

structure Dupe (f g : Mold K) (i : Rotate.Iso) (t a : K) : Prop extends
    Pose f g i t a where
  k : g.r.k = f.r.k
  ν : g.r.ν = f.r.ν
  width : g.r.w = f.r.w

namespace Dupe
variable {f g : Mold K} {i : Rotate.Iso} {t a : K} (c : Dupe f g i t a)
include c
local notation "E" => f.r.step a t

/-- Phase shift in label coordinates. -/
theorem shift (w l) : (g.half w).shot.theta (l+E) - (f.half w).shot.theta l =
    f.r.tile E / w.tau := by
  change g.fringe.tile _ / w.tau - f.fringe.tile _ / w.tau = _
  rw [c.tile c.k,←sub_div,add_sub_cancel_left]; rfl

theorem repeats {w ratio mesh} (r : Snapped f w ratio mesh)
    (ht : IntK (t/π₂)) (ha : IntK (a/π₂)) (l) :
    (f.half w).bare.Repeat ratio (g.half w).bare l (l+E) := by
  have d : ∀ j, IntK (((f.knitting π₂ ratio mesh).frame *ᵥ ((l+E)-l)) j) := by
    rw [add_sub_cancel_left]; exact r.frame ht ha
  refine ⟨?_,r.mask.knit d,r.mask.fine d ?_⟩
  · exact c.shift w l ▸ r.theta ht ha
  change ratio * g.fringe.base _ - ratio * f.fringe.base _ = _
  rw [c.base,←mul_sub,add_sub_cancel_left,Snapped.mask_formula,add_sub_cancel_left]; rfl

theorem bar (d) : g.r.bar d = f.r.bar d := by
  funext x
  simp only [Rig.bar,Rig.lo,Rig.hi,c.p,c.width,c.copy]

theorem time (l s) :
    (g.r.parse (l+E,s)).2 = (f.r.parse (l,s)).2 := by
  simp only [Rig.parse,Pi.add_apply,f.r.step_colat,add_zero,Rig.time,c.start,Rig.pace,c.pitch,c.p]

theorem stencil (d u l s) : g.r.stencil d u (l+E,s) = f.r.stencil d u (l,s) := by
  simp only [Rig.stencil,Pi.add_apply,f.r.step_colat,add_zero,c.bar,c.time]

theorem paint (w l s) : (f.half w).EchoPaint (g.half w) (l,s) (l+E,s) where
  haze _ := c.stencil _ _ l s
  mark _ := c.stencil _ _ l s
  flag := c.stencil _ _ l s
  light := c.stencil _ _ l s
  shine := by
    change g.r.bar _ ((l+E) 1) = _
    rw [c.bar,Pi.add_apply,f.r.step_colat,add_zero]; rfl
  plus := by change rise (2-s/g.r.ν) = _; rw [c.ν]; rfl
  minus := by change rise (2+s/g.r.ν) = _; rw [c.ν]; rfl
  canvas := c.stencil _ _ l s
  hinge := by change rise (0.5+s/g.r.ν) = _; rw [c.ν]; rfl

omit c in
theorem knit (w l k d) :
    (g.half w).knit (k+d) - (g.half w).knit k = (f.half w).knit (l+d) - (f.half w).knit l := by
  change w.net.knit _ - w.net.knit _ = w.net.knit _ - w.net.knit _
  simp [Pattern.knit_add]

omit c in
theorem fine (w l k d) :
    (g.half w).fine (k+d) - (g.half w).fine k = (f.half w).fine (l+d) - (f.half w).fine l := by
  change w.net.fine _ - w.net.fine _ = w.net.fine _ - w.net.fine _
  simp [Pattern.fine_add]

variable [ArcTheory] {d d' : ℝ} (r : Printed f d) (s : Printed g d')
include r s

theorem echo (fit : ∀ y, fitting f g i y) (w l) :
    (f.half w).bare.EchoLaunch i (g.half w).bare l (l+E) where
  point := c.guide_q _
  lead := c.guide_lead (fit _)
  j := c.guide_j (fit _)
  q := rfl
  p := rfl
  fringe := by
    rw [add_sub_cancel_left]
    exact c.fringe c.k r.launch s.launch fit l
  knit := .of_forall (knit (f:=f) (g:=g) _ _ _)
  fine := .of_forall (fine (f:=f) (g:=g) _ _ _)

theorem reprise (fit : ∀ y, fitting f g i y)
    {w ratio mesh} (ok : Snapped f w ratio mesh)
    {int : Prop} (jump : int → IntK (t/π₂) ∧ IntK (a/π₂)) (ink : K) :
    (f.half w).reprise i int ratio (fun _ => ink) (fun _ => ink) (g.half w) E :=
  fun _ _ _ => ⟨c.paint ..,c.echo r s fit _ _,
    fun h => c.repeats ok (jump h).1 (jump h).2 _,rfl⟩

end Dupe

namespace Printed
variable {f : Mold K} {d : ℝ} (r : Printed f d)
include r

theorem dupe {k} (h : IntK k) :
    Dupe f f .ident 0 (k*π₂) :=
  ⟨r.pose h,rfl,rfl,rfl⟩

omit r in
private theorem rev_int {x y} (h : IntK (x-y)) : IntK (y-x) :=
  neg_sub x y ▸ h.neg

theorem dup_repeat {w ratio mesh} (ok : Snapped f w ratio mesh)
    {k} (h : IntK k) (l) :
    (f.half w).bare.Repeat ratio (f.half w).bare l (l+f.r.step (k*π₂) 0) :=
  (r.dupe h).repeats ok (by simp) (by rwa [mul_div_cancel_right₀ _ Snapped.pi_ne]) _

theorem dub [ArcTheory] {w mesh} {v : Stave.Gear} (ok : Snapped f w v.ratio mesh)
    {k} (h : IntK k) (l) :
    (f.half w).bare.Dub v l (l+f.r.step (k*π₂) 0) := by
  have e := (r.dupe h).echo r r (fun _ => fitting_ident rfl) w
  have m := r.dup_repeat ok h l
  exact {
    launch := by
      rw [add_sub_cancel_left]
      refine ⟨0,fun a _ => ⟨?_,?_,(e a).j⟩⟩
      · rw [(e a).point, Rotate.Iso.pos_ident]
      · rw [(e a).lead, Rotate.Iso.m_ident, Matrix.one_mulVec]
    fringe := (e l).fringe
    q := rfl
    p := rfl
    theta := rev_int m.theta
    knit := fun i => rev_int (m.knit i)
    mask := rev_int m.mask
    knit_shift := fun _ => Dupe.knit (f:=f) (g:=f) w _ _ _
    fine_shift := fun _ => Dupe.fine (f:=f) (g:=f) w _ _ _ }

end Printed

namespace Printed
variable [ArcTheory] {f g : Mold K} {d d' : ℝ}
  (r : Printed f d) (s : Printed g d') (e : g.r = f.r)
include r s e

omit [ArcTheory] in
theorem same : Dupe f g .ident 0 0 :=
  { copy := congrArg _ e
    p := congrArg _ e
    spin := congrArg _ e
    pitch := congrArg _ e
    spin_ne := r.rig.s_pos.ne'
    zoom := r.zoom
    zoom' := s.zoom
    sight := fun _ _ => by rw [e,sway_zero,Rotate.Iso.pos_ident]
    k := congrArg _ e
    ν := congrArg _ e
    width := congrArg _ e }

omit r s e [ArcTheory] in
private theorem zero (l) : l + f.r.step 0 0 = l := by
  rw [add_eq_left]; simp [Rig.step,Rig.pack,Rig.form]

theorem twin {l} (fit : agrees f g .ident (f.guide.q l)) (w) :
    (f.half w).bare.Twin (g.half w).bare l := by
  have c := r.same s e
  exact {
    point := by simpa only [zero,Rotate.Iso.pos_ident] using! (c.guide_q l).symm
    lead := by
      simpa only [zero,Rotate.Iso.m_ident,Matrix.one_mulVec] using! (c.guide_lead fit.fits).symm
    j := by simpa only [zero] using! (c.guide_j fit.fits).symm
    tile := by change f.r.tile l = g.r.tile l; rw [e]
    base := by change f.C * _ = g.C * _; rw [c.C]
    tilt := by simpa only [zero] using! (c.tilt c.k fit.fits).symm
    focus := by simpa only [zero] using! (c.fringe_focus c.k r.launch s.launch fit).symm
    bias := by simpa only [zero] using! (c.bias c.k fit.fits).symm
    q := rfl
    p := rfl
    knit := rfl
    fine := rfl }

theorem tip {z} (h : z ∈ field f.r.p)
    (fit : ∀ y ∈ back f z, f.g =ᶠ[nhdsZ (f.place y)] g.g) (w) :
    (f.half w).Tip (g.half w) (f.r.encode z) := by
  have p := (r.same s e).paint w (f.r.encode z).1 (f.r.encode z).2
  rw [zero] at p
  have a := r.at_launch h (P:=agrees f g .ident) (fun y l => agrees_ident (fit y l))
  exact ⟨p.light.symm,p.flag.symm,p.shine.symm,p.canvas.symm,p.hinge.symm,
    r.twin s e a w,fun i => r.prefixes h (P:=fun x => f.g =ᶠ[nhdsZ x] g.g) fit i⟩

end Printed

/-! ## Detour through label coordinates

For registration, chirp bounds and angle comparisons we want the
change of coordinates both ways. With its true determinant (it
matters that one label is thin).
-/

def join (d : Coord K) := Geod.pack d.1 d.2

theorem mul_join (q : Fin 3 → Pt K) (t) (d : Coord K) :
    basis4 q t *ᵥ join d = d.1 0 • q 0 + d.1 1 • q 1 + d.1 2 • q 2 + d.2 • t := by
  funext i
  simp only [basis4,Matrix.mulVec,Matrix.of_apply,join,Geod.pack,dotProduct]
  rw [Fin.sum_univ_castSucc]
  simp [Fin.sum_univ_three,mul_comm]
  rfl

theorem apply_jac [ArcTheory] {g : Guide K} {a} (h : HolAt g.Z a) (d) :
    difZ g.Z a d = g.jac a *ᵥ join d := by
  rw [Guide.jac,mul_join,Guide.heading]
  simp only [←h.difZ_dir_smul,←h.difZ_dir_add]
  congr 1
  refine Prod.ext ?_ (by simp)
  funext i
  fin_cases i <;> simp

theorem tile_coordinates (f : Mold K) (l) (d : Coord K) :
    (fun i => difZ f.fringe.tile l (Wing.unit i).1) ⬝ᵥ join d =
      f.r.k * (d.1 2 / f.r.s) := by
  rw [join,dotProduct,Fin.sum_univ_castSucc]
  simp [Geod.pack,Fin.sum_univ_three,f.tile,Wing.unit]
  ring

theorem grad_apply [ArcTheory] {f : Mold K} {a}
    (h : HolAt f.guide.Z a) (det : (f.guide.jac a).det ≠ 0) (w d) :
    (f.half w).grad a ⬝ᵥ difZ f.guide.Z a d = f.r.k * (d.1 2 / f.r.s) := by
  rw [Half.grad,apply_jac h,Matrix.mulVec_transpose]
  change (_ ᵥ* (f.guide.jac a)⁻¹) ⬝ᵥ _ = _
  rw [←Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det),Matrix.one_mulVec]
  exact tile_coordinates ..

namespace Crossing
variable [ArcTheory] {r : Rig K} {z : Param K} (h : HolAt r.encode z)
include h

theorem labels (d) : (difZ r.encode z d).1 = r.pack d.1 := by
  suffices m : HasDifZ (fun y => r.pack y.1) z d (r.pack d.1) from
    (h.hasDifZ d).fst.difZ.symm.trans m.difZ
  have i := (HasDifZ.id (x:=z) (v:=d)).fst
  apply hasDifZ_pi_iff.mpr
  intro j; fin_cases j
  · exact i.apply 0
  · exact i.apply 1
  · simp [Rig.pack,Rig.form,div_eq_mul_inv]
    exact ((HasDifZ.const r.s).mul (((i.apply 2).mul (.const _)).add
      ((HasDifZ.const _).mul (i.apply 0)))).congr_value (by simp)

theorem clock :
    difZ r.encode z (0,1) = (0, (r.pace (z.1 1))⁻¹) := by
  refine Prod.ext ?_ ?_
  · rw [labels h]
    funext j; fin_cases j <;> simp [Rig.pack,Rig.form]
  rw [←(h.hasDifZ (0,1)).snd.difZ,←difZ_line]
  simp only [Rig.encode,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_zero,add_zero,smul_eq_mul,mul_one,Rig.tick,div_eq_mul_inv]
  apply HasDifZ.difZ
  exact ((((HasDifZ.const z.2).add .id).sub (.const _)).mul (.const _)).congr_value (by simp)

theorem det : (jacobian (fun d => join (difZ r.encode z d))).det =
    (r.pace (z.1 1))⁻¹ * (r.s / sqrt 27) := by
  let M := jacobian (fun d => join (difZ r.encode z d))
  have i (k : Fin 3) (j) : M k.castSucc j = r.pack (axis j).1 k := by
    simp only [M,jacobian,Matrix.of_apply,join,Geod.pack,Fin.snoc_castSucc,labels h]
  have b (k : Fin 3) : M k.castSucc 3 = 0 := by
    rw [i]
    fin_cases k <;> simp [axis,Rig.pack,Rig.form]
  have l : M 3 3 = (r.pace (z.1 1))⁻¹ := by
    change join (difZ r.encode z (0,1)) 3 = _
    rw [clock h]; rfl
  rw [Matrix.det_succ_column M 3, Fin.sum_univ_castSucc]
  simp only [b,mul_zero,zero_mul,Finset.sum_const_zero,zero_add]
  rw [show (3:Fin 4) = Fin.last 3 from rfl,Fin.succAbove_last]
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply,i]
  rw [show Fin.last 3 = 3 from rfl,l]
  simp [show (Fin.castSucc (2 : Fin 3)) = 2 by rfl, axis,Rig.pack,Rig.form,div_eq_mul_inv]
  norm_num

end Crossing

namespace Printed
variable [ShootAPI] [ArcTheory] {f : Mold K} {u} (r : Printed f u)
include r

section
variable {z} (h : z ∈ field f.r.p)
include h

omit [ArcTheory] in
theorem holZ : HolAt f.guide.Z (f.r.encode z) :=
  let ⟨_,g⟩ := r.safe h
  (hol_ride g).fst

theorem holPlace : HolAt f.place z :=
  ((r.holZ h).comp (f:=f.r.encode) (r.encode h)).congr ((field_open h).mono fun _ => r.match_place)

theorem dif (d) :
    difZ f.place z d =
      difZ f.guide.Z (f.r.encode z) (difZ f.r.encode z d) :=
  ((((r.encode h).hasDifZ d).comp (r.holZ h)).congr
    ((field_open h).mono fun _ => r.match_place)).difZ

theorem det :
    (jacobian (difZ f.place z)).det =
      (f.guide.jac (f.r.encode z)).det * ((f.r.pace (z.1 1))⁻¹ * (f.r.s / sqrt 27)) := by
  rw [←Crossing.det (r.encode h),←Matrix.det_mul]
  congr 1
  ext i j
  change difZ f.place z (axis j) i = _
  rw [r.dif h,apply_jac (r.holZ h)]
  rfl

theorem gradient (m : (f.guide.jac (f.r.encode z)).det ≠ 0) (w d) :
    (f.half w).grad (f.r.encode z) ⬝ᵥ difZ f.place z d =
      f.r.k * f.r.form d.1 := by
  rw [r.dif h, grad_apply (r.holZ h) m, Crossing.labels (r.encode h)]
  exact congrArg _ (mul_div_cancel_left₀ _ r.rig.s_pos.ne')

theorem heading :
    f.guide.heading (f.r.encode z) = f.r.pace (z.1 1) • difZ f.place z (0,1) := by
  rw [Guide.heading,r.dif h,Crossing.clock (r.encode h),←(r.holZ h).difZ_dir_smul]
  simp only [Prod.smul_mk,smul_zero,smul_eq_mul,mul_inv_cancel₀ (f.r.pace_pos _).ne']

end

theorem jac_box (s : f.course.Sound f.r.p f.r.s) {z}
    (e : z ∈ Course.sheet f.r.p) :
    |(f.guide.jac (f.r.encode z)).det| ∈ Set.Icc (f.r.p^5) (f.r.p^5)⁻¹ := by
  have m := s.jac f.r.south z e
  rw [show f.course.place f.r.s f.r.south = f.place from rfl,
      r.det (sheet_field r.rig.p_pos e)] at m
  obtain ⟨a,b⟩ := m
  obtain ⟨c,d⟩ := f.r.pace_range (z.1 1)
  change _ ≤ _ ∧ _ ≤ _
  simp only [show (sqrt 27 : K) = K.sqrt 27 from rfl] at a b
  kgrow [a,b,c,d,r.rig.p_pos,r.rig.small,r.rig.s_pos,
    show (1:K) / 2^5 ≤ 0.05 by norm_num, show (0.001:K) ≤ 1/2^8 by norm_num,
    show (12:K) ≤ 2^5 by norm_num, show (2:K) ≤ 27 by norm_num, show (27:K) ≤ 2^6 by norm_num]

theorem jac_ne (s : f.course.Sound f.r.p f.r.s) {z}
    (e : z ∈ Course.sheet f.r.p) : (f.guide.jac (f.r.encode z)).det ≠ 0 :=
  abs_pos.mp ((pow_pos r.rig.p_pos _).trans_le (r.jac_box s e).1)

end Printed

/-! ## Chart-facing laws -/

structure Framed (f : Mold K) (u : ℝ) : Prop extends Printed f u where
  sound : f.course.Sound f.r.p f.r.s
  fringe {z} : z ∈ field f.r.p → f.fringe.Ready u f.guide (f.r.encode z).1
  parse {z} : z ∈ field f.r.p → HolAt f.r.parse (f.r.encode z)

namespace Framed
variable [ArcTheory] {f : Mold K} {u} (r : Framed f u)
include r

section
variable {z} (e : z ∈ Course.sheet f.r.p)
include e

omit [ArcTheory] in
theorem field_mem : z ∈ field f.r.p := sheet_field r.rig.p_pos e

theorem token (w) : Token u (f.half w).shot f.guide f.fringe (f.r.encode z) where
  g := rfl
  tile := rfl
  u := rfl
  hit := rfl
  pos := Mold.window r.rig e (r.parse (r.field_mem e)) w
  guide := r.safe (r.field_mem e)
  fringe := r.fringe (r.field_mem e)

theorem bare_token (w) : Token u (f.half w).bare.shot f.guide f.fringe (f.r.encode z) where
  g := rfl
  tile := rfl
  u := rfl
  hit := rfl
  pos := Mold.window r.rig e (r.parse (r.field_mem e)) w
  guide := r.safe (r.field_mem e)
  fringe := r.fringe (r.field_mem e)

theorem head [LensTheory] (w) :
    (f.half w).shot.head 0 (f.r.encode z) = f.guide.heading (f.r.encode z) :=
  (r.token e w).facts.head

end

variable [ShootAPI] [LensTheory]

theorem cinch (w) : Cinch f.r f.course (f.half w) where
  ok := r.rig
  shine := rfl
  canvas := rfl
  light := rfl
  mark _ := rfl
  flag := rfl
  haze _ := rfl
  ink := rfl
  tag := rfl
  hinge := rfl
  plus := rfl
  minus := rfl
  tile := rfl
  pos e := (eq_of_eventuallyEq_nhdsZ (r.token e w).pos).trans (r.match_place (r.field_mem e))
  guide e := r.match_place (r.field_mem e)
  head e := (r.head e w).trans (r.heading (r.field_mem e))
  grad e d := r.gradient (r.field_mem e) (r.jac_ne r.sound e) w d

theorem chart {w a} (h : (f.half w).Check a) : f.r.parse a ∈ Course.sheet f.r.p :=
  (r.cinch w).sheet (by rw [(r.cinch w).check h]; exact one_pos)

theorem hemisphere {g u'} (s : Framed g u')
    {w w' a b} (h : (f.half w).Check a) (k : (g.half w').Check b)
    (e : (f.half w).win.pos a = (g.half w').win.pos b) :
    f.r.south = g.r.south := by
  rw [(r.cinch w).pos_parse (r.chart h),(s.cinch w').pos_parse (s.chart k)] at e
  exact r.side s.toPrinted (r.field_mem (r.chart h)) (s.field_mem (s.chart k)) e

theorem align [MatchAPI] {w a b}
    (h : (f.half w).Check a) (k : (f.half w).Check b)
    (e : (f.half w).win.pos a = (f.half w).win.pos b) :
    f.guide.heading a = f.guide.heading b := by
  rw [(r.cinch w).pos_parse (r.chart h),(r.cinch w).pos_parse (r.chart k)] at e
  have d := r.sound.inj _ (r.chart k) (r.chart h) e
  simpa only [r.rig.encode_parse] using r.aligned (r.field_mem (r.chart k)) d

theorem repeat_check {w a b ratio mesh} (ok : Snapped f w ratio mesh)
    (h : (f.half w).Check a) (k : (f.half w).Check b)
    (e : (f.half w).win.pos a = (f.half w).win.pos b) :
    IntK ((f.half w).shot.theta a.1 - (f.half w).shot.theta b.1) := by
  obtain ⟨_,m,rfl⟩ := (r.cinch w).deck r.sound k h e.symm
  exact (r.dup_repeat ok m b.1).theta

omit r in
theorem duo {g : Bool → Mold K} {w u ratio mesh} {v : Stave.Gear}
    (tiled : v.tiled = true) (k : ∀ i, Framed (g i) u) (side : ∀ i, (g i).r.south = i)
    (ok : ∀ i, Snapped (g i) w ratio mesh) :
    Half.Duo v (fun i => (g i).half w) where
  disjoint e := by rw [tiled] at e; cases e
  agree {i j a b} e m n := by
    have ha : ((g i).half w).Check a := .inl (.inr m)
    have hb : ((g j).half w).Check b := n.imp_left fun l => .inr l
    have s := (k i).hemisphere (k j) ha hb e
    rw [side,side] at s
    subst j
    rw [←mul_sub]
    exact IntK.mul (by cases i; exact .one; exact IntK.one.neg) ((k i).repeat_check (ok i) ha hb e)

end Framed

/-! ## Tagged-label growth -/

section
open ZoomCalc.BigZ ZoomCalc.Cart

variable [GenericTheory] {f : Mold K} {w : Wick K} {err tiny : K}

theorem date_bound (c : f.course.Ready f.r.p f.r.copy err tiny) (hp : 0 < f.r.p)
    (m : err ≤ 1) {z} (e : z ∈ Course.sheet f.r.p) :
    |z.1 2| ≤ |f.place z 0| + 20 := by
  have h : z ∈ band f.r.p :=
    ⟨⟨by linarith only [hp,e.1.1],by linarith only [hp,e.1.2]⟩,e.2.trans (by norm_num)⟩
  have k := ((size_fst_le _).trans (c.pos z h)).trans m
  rw [size_k] at k
  change |(f.course z).1 - (_ + sqrt 27*z.2)| ≤ 1 at k
  have s : |sqrt 27*z.2| ≤ 16 := by
    rw [abs_mul]
    apply (mul_le_mul (show |(sqrt 27 : K)| ≤ 8 from ?_) h.2 (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
    change |K.sqrt _| ≤ _
    nlinarith only [sq_abs (K.sqrt 27),K.sq_sqrt (by norm_num : (0:K) ≤ 27)]
  have j : |f.place z 0| = |(f.course z).1| := by
    rw [Mold.place, Course.place,flip_date,abs_mul]
    cases f.r.south <;> simp [cart]
  rw [j]
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp k).2,(abs_le.mp s).2,neg_abs_le (f.course z).1]
  · linarith only [(abs_le.mp k).1,(abs_le.mp s).1,le_abs_self (f.course z).1]

omit [GenericTheory] in
theorem tag_angle (j) (c : Cinch f.r f.course (f.half w)) {a}
    (h : 0 < (f.half w).win.tag j a) : |a.1 0| ≤ 8 := by
  have m := Turn.size (c.tag_live h)
  rw [abs_div,abs_of_pos (mul_pos (by norm_num) K.pi_pos),
    div_le_one (mul_pos (by norm_num) K.pi_pos)] at m
  exact m.trans (by kgrow [])

theorem label_size (r : f.r.OK) (hs : f.r.s ≤ 1)
    {z} (e : z ∈ Course.sheet f.r.p) (h : |z.1 0| ≤ 8) :
    size (f.r.encode z) ≤ |z.1 2| + 50 := by
  have b : |f.r.copy.sign * f.r.ℓ| ≤ 1 := by
    have i : |(f.r.copy.sign : K)| = 1 := by cases f.r.copy <;> simp [Copy.sign]
    rw [abs_mul,i,one_mul,abs_le]
    constructor
    · linarith only [r.pitch.1,r.p_pos]
    · linarith only [r.pitch.2,r.small]
  have y := le_add_of_nonneg_left (a:=(50:K)) (abs_nonneg (z.1 2))
  apply size_prod_le
  · apply size_pi_le (le_trans (by norm_num) y)
    intro j
    rw [size_k]
    fin_cases j
    · exact h.trans ((by norm_num : (8:K) ≤ 50).trans y)
    · change |z.1 1| ≤ _
      apply le_trans _ y
      rw [abs_of_nonneg ((mul_nonneg (by norm_num) r.p_pos.le).trans e.1.1)]
      linarith only [e.1.2,r.small]
    · change |f.r.s * (f.r.form z.1)| ≤ _
      rw [abs_mul,abs_of_pos r.s_pos]
      refine (mul_le_of_le_one_left (abs_nonneg _) hs).trans ?_
      rw [Rig.form]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_div]
        exact div_le_self (abs_nonneg _) (show (1:K) ≤ |K.sqrt 27| by kgrow [])
      · rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) b).trans (h.trans (by norm_num))
  · rw [size_k]; exact (r.tick_abs (e.2.trans (by norm_num))).trans y

theorem growth (c : Cinch f.r f.course (f.half w)) (s : f.r.s ≤ 1)
    (t : f.course.Ready f.r.p f.r.copy err tiny) (m : err ≤ 1)
    (l : 10 ≤ w.tau⁻¹) {a} (h : (f.half w).win.Tagged a) :
    size a ≤ (1 + |(f.half w).win.pos a 0| + w.tau⁻¹)^2 := by
  have e := c.sheet (b:=a) (by rw [c.check (.inr h)]; exact one_pos)
  obtain ⟨j,k⟩ := h
  have y := label_size c.ok s e (tag_angle (a:=a) j c ((by norm_num : (0:K)<1/10).trans k))
  rw [c.ok.encode_parse] at y
  refine y.trans ?_
  rw [c.pos_parse e]
  change _ ≤ (1 + |f.place _ 0| + _)^2
  nlinarith only [l,date_bound t c.ok.p_pos m e,abs_nonneg (f.place (f.r.parse a) 0),
    sq_nonneg (1 + |f.place (f.r.parse a) 0| + w.tau⁻¹ - 10)]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Launcher
