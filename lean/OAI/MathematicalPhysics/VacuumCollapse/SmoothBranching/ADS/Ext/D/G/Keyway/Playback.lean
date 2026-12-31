module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.Album
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisBlind
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Bands

/-!
# Frame geometry

Set up the exact pose on a focused sleeve. Here: the metric and coordinates.
Actor geometry next. No slot economics yet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc
open scoped Classical Matrix

variable [Request] [Design] [Forecast] {m : Menu}

variable [Zoom]

open DSL Lyre Head D.Geo DSL.Geo Stave

/-- One local pose of the film, including the actor environment (`set`).
We explicitly install the selected `Skin`, for definitional convenience. -/
structure Shot [Flute] (i : Issue) where
  credible : i.Credible
  set : SkyYard i.menu
  e : EChi
  h : Hue i.menu
  σ : Sky
  l : Launch K
  L : KC
  gallery :
    Gallery ((i.alter e).old h l) ((i.alter e).scene i.ann h L l) i.ann.gCart
      (dilation i.menu i.y.f)
  enjoys : (i.alter e).enjoys h
  cut : Lifts (i.alter e).kit.cut
  xi (z) : (i.alter e).xi 0 z = 1

namespace Shot

variable [Flute] {i : Issue} (x : Shot i)

def y : SkyYard i.menu :=
  { x.set with skin := i.alter x.e }

abbrev v := (i.alter x.e).old x.h x.l
abbrev full := (i.alter x.e).scene i.ann x.h x.L x.l
abbrev A (_ : Shot i) := dilation i.menu i.y.f
abbrev width := bands x.A x.full.w
abbrev wide := bands x.A x.full.g
abbrev s := focus x.full x.width
abbrev a := x.v.warp

theorem dil : 100 * x.s.N ≤ x.A := by
  change 100 * (i.y.f * Spice.hard i.menu) ≤ _
  eprice [i.y.pos]

theorem width_reserve (j : Fin 4) (h : j ≠ 3) :
    x.width j ≤ -(3*x.s.N) := by
  have hv : 0 < x.s.N := x.gallery.good.tariff.N_pos
  fin_cases j <;> simp [width,bands] at * <;> linarith [x.dil]

theorem width_h (j : Fin 4) (h : j ≠ 3) : x.width j ≤ x.full.R := by
  refine (x.width_reserve j h).trans ?_
  change -(3*x.full.N) ≤ -2*x.full.h
  have ht : x.full.toTariff.Good := x.gallery.good.tariff
  linarith [ht.N_pos, ht.h_lt_N]

theorem width_solo : x.width ≤ Solo.rate x.s.R x.s.w := by
  intro j
  unfold Solo.rate
  split
  · subst j; exact le_rfl
  · exact x.width_h j ‹_›

omit [Request] [Design] [Forecast] [Zoom] [Flute] in
theorem bands_le {a g w : ℝ} (hw : g ≤ w) : bands a g ≤ bands a w := by
  intro j; fin_cases j <;> first | exact le_rfl | exact hw

omit [Request] [Design] [Forecast] [Zoom] [Flute] in
theorem bands_same {a g w : ℝ} (j : Fin 4) (e : j ≠ 3) :
    bands a g j ≤ bands a w j := by
  fin_cases j <;> first | exact le_rfl | exact (e rfl).elim

theorem wide_width : x.wide ≤ x.width := bands_le x.gallery.good.tariff.g_lt_w.le

theorem wide_stable {z} (hz : z ∈ x.s.D) : box x.wide z ⊆ x.s.D :=
  Set.subset_inter (x.gallery.stable z hz.1) (focus.wide bands_same hz.2)

def r : Radius x.s where
  cost := x.width
  reserve := x.width_reserve
  stable hz := (box_anti x.wide_width).trans (x.wide_stable hz)

def p : Podium x.y x.h where
  σ := x.σ
  l := x.l
  a := x.a
  s := x.s
  r := x.r

def screen : Screen i where
  e := x.e
  h := x.h
  y := x.y
  L := x.L
  p := x.p

theorem good : x.s.Good :=
  focus.good x.gallery.good x.width_h

theorem covers {V : Type} [Arcs V] {f : K4 → V}
    (h : Span x.full.D x.A x.full.g f) : x.r.Covers f :=
  fun _ hz => (h _ hz.1).mono (box_anti x.wide_width)

theorem ready : x.r.Ready where
  bg := x.covers x.gallery.bg
  μ := x.covers x.gallery.μ
  Γ := x.covers x.gallery.Γ
  screen := x.covers x.gallery.upper
  pol := x.covers x.gallery.pol
  amp := x.covers x.gallery.amp

theorem hit : x.r.Covers x.p.hit := x.covers x.gallery.hit
theorem jac : x.r.Covers x.p.jac := x.covers x.gallery.jac

theorem mark {z} (hz : z ∈ x.s.D) : Attached (i.roll.wing x.h) (x.a z) := hz.1.1
theorem shutter {z} (hz : z ∈ x.s.D) : x.p.hit z ∈ x.y.skin.shutter := hz.1.2

theorem differential {z} (hz : z ∈ x.s.D) :
    x.p.jac z = Cal.Jac x.p.hit z :=
  Matrix.ext (x.gallery.derivative z hz.1)

theorem unit_ne : unit x.y ≠ 0 :=
  mul_ne_zero x.gallery.beta.low.ne_zero x.gallery.unit_low.ne_zero

theorem low {z} (hz : z ∈ x.s.D) :
    Low (4*x.A + x.s.g) (x.p.jac z).det :=
  x.gallery.jac_det z hz.1

theorem tiny {z} (hz : z ∈ x.s.D) :
    |x.y.kit.tiny| ≤ |(x.p.jac z).det| := by
  have hm : Price (i.y.f * 100) x.y.kit.tiny := .mon _
  refine ((hm.high ?_).abs_lt (x.low hz)).le
  change 4*x.A + (i.y.f * (db i.menu * c 8.5)) < _
  eprice [i.y.pos]

theorem fits {z} (hz : z ∈ x.s.D) : Boost.Fits x.p.boost x.p.hit z where
  chart := {
    nice := fun j => ((x.hit hz).at_box mem_box_self).apply j
    det_ne := by rw [← x.differential hz]; exact (x.low hz).ne_zero
  }
  jac := by
    change NearZ z {z | x.p.jac z = Cal.Jac x.p.hit z}
    exact ((WideZ.box x.r.cost z).near mem_box_self).mono (fun _ h => x.differential (x.r.stable hz h))
  scale := Filter.Eventually.of_forall fun _ => rfl
  ne := x.unit_ne

theorem pass : x.p.Pass where
  a := rfl
  hinge _ := rfl
  left _ := rfl
  right _ := rfl
  taper _ := rfl
  lower _ := rfl
  upper _ := rfl
  pol _ := rfl
  amp _ := rfl
  μ _ := rfl
  ν hz := (x.gallery.vol_abs _ hz.1).2
  clip hz := clipInv_of_le (x.tiny hz)
  jac_lifts := x.gallery.jac_lifts.mono focus.sub
  hit_lifts := x.gallery.hit_lifts
  fits := x.fits

theorem dilation_pos : 0 < x.A :=
  lt_of_lt_of_le (mul_pos (by norm_num) x.good.tariff.N_pos) x.dil

theorem stretch (j) :
    Price (![2*x.A,x.A,x.A,0] j) (x.v.stretch j) := by
  have h : Price x.A x.v.beta := x.gallery.beta.price
  fin_cases j
  · change Price (2*x.A) (x.v.beta ^ 2)
    rw [pow_two,two_mul]
    exact h.mul h
  · exact h
  · exact h
  · exact Price.one

theorem stretch_price : Price 0 (Matrix.diagonal x.v.stretch) := by
  intro j k
  rw [Matrix.diagonal_apply]
  split
  · refine (x.stretch j).mono ?_
    fin_cases j <;> simp [x.dilation_pos.le]
  · exact Price.zero

theorem jac_price {z} (hz : z ∈ x.s.D) : Price (-x.s.g) (x.p.jac z) :=
  ((x.gallery.J z hz.1).mul x.stretch_price).mono (by rw [add_zero]; exact le_rfl)

theorem lifts : Lifts x.a :=
  .pair (.pi fun _ => .add (.const _) (.mul (.const _) (.apply .id _))) (.apply .id _)

theorem reg {U} : Hol x.a U :=
  .pair (hol_pi_iff.mpr fun _ => .add (.const _) (.mul (.const _) (.apply .id _))) (.apply .id _)

theorem dif (z : K4) (j : Fin 4) :
    HasDifZ x.a z (Pi.single j 1) (x.v.stretch j • Wing.unit j) := by
  refine HasDifZ.pair (hasDifZ_pi_iff.mpr (fun k => ?_)) ?_
  · refine ((HasDifZ.const (x.l k)).add
      ((HasDifZ.id.apply k.castSucc).const_smul (x.v.stretch k.castSucc))).congr_value ?_
    change 0 + _ = x.v.stretch j * (if k.castSucc = j then 1 else 0)
    rw [zero_add, smul_eq_mul, Pi.single_apply]
    split
    · subst j; rfl
    rw [mul_zero, mul_zero]
  · refine (HasDifZ.id.apply 3).congr_value ?_
    change _ = x.v.stretch j * (if 3 = j then 1 else 0)
    rw [Pi.single_apply]
    split
    · subst j; rw [mul_one]; rfl
    rw [mul_zero]

theorem headroom : x.s.w ≤ 0.4*x.A := by
  have h := x.good.tariff
  linarith [x.dil,h.N_pos,h.h_lt_N,h.w_lt_h]

omit [Request] [Design] [Forecast] [Zoom] [Flute] in
theorem transverse {d P : ℝ} (hd : 0 < d) (k : Fin 3) :
    0.4*d ≤ ![2*d,d,d,0] k.castSucc + bands d P k.castSucc := by
  fin_cases k <;> simp [bands] <;> linarith

theorem move {P : ℝ} (hP : P ≤ 0.4*x.A) {z z'} (h : z' ∈ box (bands x.A P) z) :
    High P (x.a z' - x.a z) := by
  apply High.pair
  · refine high_pi_iff.mpr (fun k => ?_)
    rw [Pi.sub_apply, View.warp_fst, View.warp_fst, add_sub_add_left_eq_sub, ← mul_sub]
    exact ((x.stretch _).mul_high (h k.castSucc)).mono
      (hP.trans (transverse x.dilation_pos k))
  · exact h 3

theorem launch {z} (hz : z ∈ x.s.D) :
    High (0.4*x.A) ((x.a z).1 - x.l) := by
  refine high_pi_iff.mpr (fun k => ?_)
  rw [Pi.sub_apply,View.warp_fst]
  change High _ (x.l k + _ - x.l k)
  rw [add_sub_cancel_left]
  exact ((x.stretch _).mul_high (hz.2 k.castSucc (by fin_cases k <;> decide))).mono
    (transverse x.dilation_pos k)

end Shot

end

/-!
# Light cone for playback
Raw chart movement and emitter width. In physical coordinates.
-/

section

open ZoomCalc
open scoped Classical Matrix

variable [Zoom]

open DSL Stave D.Geo DSL.Geo Head Lyre

abbrev Layer := Unit → K

/-- A lucid wing; `fee` can be taken at the short scale of the geometry,
well below the playback reserve. -/
structure Lucid (w : Wing K) (fee : ℝ) : Prop where
  clear : ∃ r : Gear, fee = r.b ∧ 0 ∈ r.portal ∧
    Wing.Quality r (fun _ : Layer => w) ∧ ∃ g, w.Legal r g

namespace Lucid

variable {w : Wing K} {b : ℝ} (h : Lucid w b)
include h

theorem geometry : Chart.Quality b b (fun _ : Layer => w.chart) := by
  obtain ⟨_,rfl,_,q,_⟩ := h.clear; exact q.chart

theorem chart : w.chart.Legal := h.geometry.legal 0

theorem lit {a} (ha : Attached w a) : Bright (w.chart.light a) := by
  obtain ⟨_,_,_,_,_,l⟩ := h.clear
  have e : Bright (w.canvas a) := ⟨0.5, by norm_num, ha.2 _ (by norm_num)⟩
  rw [l.aperture.light e.pos]
  exact bright_one

theorem light_price (a) : Price 0 (w.chart.light a) := by
  apply Price.one.of_abs_le
  rw [abs_of_nonneg (h.chart.light a).1,abs_one]
  exact (h.chart.light a).2

theorem slide [ArcTheory] {x y : Layer × Coord K}
    (hx : Bright (w.chart.light x.2)) (hy : y ∈ disc b x) :
    Bright (w.chart.light y.2) :=
  hx.congr ((h.geometry.light.hol x).mapsTo_disc (fun _ _ => h.light_price _) hy)

omit h in
theorem embed {p : ℝ} {x y : Coord K} (d : High p (y-x)) :
    High p (((0:Layer),y) - (0,x)) :=
  High.pair (by simp only [sub_self]; exact High.zero) d

theorem stable [ArcTheory] {x y} (hx : Bright (w.chart.light x)) (d : High b (y-x)) :
    Bright (w.chart.light y) := h.slide hx (embed d)

theorem move [ArcTheory] {x y} (hx : Bright (w.chart.light x))
    {p} (le : b ≤ p) (d : High p (y-x)) :
    High (p-b) (w.chart.pos y - w.chart.pos x) := by
  rw [sub_eq_add_neg, add_comm]
  exact (h.geometry.pos.hol (0,x)).high_sub_of_difZ
    (fun _ hz _ c => h.geometry.dif_pos (h.slide hx hz).pos c)
    ((embed d).mono le) mem_disc_self (embed d)

theorem field_regular (x) : Hol (w.w 0) (disc b x) := by
  obtain ⟨r,rfl,_,q,_⟩ := h.clear
  exact (q.w.hol 0 (0,x)).comp
    (f := fun y => (0,0,y))
    (.pair (.const _) (.pair (.const _) .id))
    (fun _ hx => ⟨mem_disc_self,embed hx⟩)

theorem field_price {x} (hx : Bright (w.chart.light x)) :
    Price (-b) (w.w 0 x) := by
  obtain ⟨_,rfl,z,_,_,l⟩ := h.clear
  exact (l.pose z hx).w

theorem resonance [ArcTheory] [ElemTheory] {p q} (hp : b ≤ p) (slack : 2*b - q ≤ p)
    {x} (hx : Bright (w.chart.light x)) {M} (m : Price q M) :
    Hol (fun y => KC.phase (contract (w.w 0 y) M)) (disc p x) := by
  let f y := contract (w.w 0 y) M
  have hol : Hol f (disc b x) :=
    .sum (fun _ _ => .sum (fun _ _ => .mul
      (((h.field_regular x).apply _).apply _) (.const _)))
  have price (y) (hy : y ∈ disc b x) : Price (-b + q) (f y) :=
    .sum (fun i _ => .sum (fun j _ => .mul
      (h.field_price (h.stable hx hy) i j) (m i j)))
  intro a arc path
  have inb : Set.MapsTo a delta (disc b x) :=
    path.mono_right (disc_anti hp)
  refine (hol arc inb).phase (fun t ht => ?_)
  exact (hol.high_sub_disc price (inb ht) (inb zero_mem_delta)
    (q := p) ((disc_eq (path zero_mem_delta)).ge (path ht))).price.mono (by linarith)

theorem shine : Lifts w.shine := by
  obtain ⟨_,_,_,q,_⟩ := h.clear
  exact q.shine.lifts.comp (.pair (.const 0) .id) (fun _ _ => trivial)

theorem canvas : Lifts w.canvas := by
  obtain ⟨_,_,_,q,_⟩ := h.clear
  exact q.canvas.lifts.comp (.pair (.const 0) .id) (fun _ _ => trivial)

end Lucid

structure Ripples (s : Spindle K) (d : ℝ) : Prop where
  lucid : Lucid s.wing (2.01*d)
  center {a l} : Attached s.wing a →
    Price (2*d) (a.1 - l) → s.center a.1 = s.center l

theorem ripples (c : Coil) (u : c.Tuned) {r} (f : c.Fits r) (e : 2.01*c.fee = r.b) :
    Ripples c.spindle c.fee where
  lucid := {
    clear := by
      refine ⟨r, e, ?_, u.quality f Unit, _, u.legal f (by intros; rfl)⟩
      simp [Gear.portal, f.tiled]
  }
  center {a l} ha d := by
    have bright : Bright (c.wing.shine a.1) := ⟨0.5, by norm_num, ha.1 _ (by norm_num)⟩
    obtain ⟨y, y0, p⟩ := u.lit.pure bright.pos
    have v : c.pure y l := by
      change Price _ (l 2 - y)
      rw [show l 2 - y = (a.1 2 - y) - (a.1 2 - l 2) by ring]
      exact Price.sub p (d 2)
    rw [(u.labels y0 p).center,(u.labels y0 v).center]

variable [Request] [Design] [Forecast]
variable [Camera] [CameraLaw] [Flute] [Pen.Press] [Heads] {i : Issue}

theorem issue_ripples (hi : i.Credible) (h : Hue i.menu) :
    Ripples (i.roll.spindle h) (i.y.f * h.band.scale) := by
  rw [hi.receipt.spindle h]
  obtain ⟨_,a⟩ := CameraLaw.album _ (hi.ready.picture h.band)
  exact ripples _ (a.tuned h.seat) (a.fits h.seat) rfl

end

/-!
# Playback geometry
Price comparisons; the chamber packet. The slit itself uses a narrower inset.
-/

section

open ZoomCalc
open scoped Classical Matrix

variable [Request] [Design] [Forecast] {m : Menu}

open DSL Lyre Head D.Geo DSL.Geo Stave

abbrev media (f : ℝ) (h : Hue m) := 2.01 * (f*h.band.scale)
abbrev toll (f : ℝ) (h : Hue m) := f * (2*h.band.scale + h.band.chirp)

/-- Fit of all fees on an aperture. -/
structure Scale (f : ℝ) (h : Hue m) (r : Solo.Tariff) : Prop where
  cp : Roll.yawFee m f ≤ r.p
  cn : 2*r.N ≤ dilation m f - Roll.aperture f h
  iris : Roll.aperture f h ≤ r.w
  width : r.p ≤ r.w - media f h
  fee : media f h ≤ r.p
  sign : 0 ≤ media f h
  tune : 2 * media f h - -toll f h ≤ r.p
  center : 2*(f*h.band.scale) ≤ 0.4*dilation m f
  gap : f*h.band.grid < f*h.band.pulse
  drift : f*h.band.pulse ≤ -r.p + 0.4*dilation m f
  mask : f*h.mask ≤ r.p
  fix : Roll.clarity m f ≤ r.p

theorem scale {f : ℝ} (pos : 0 < f) (h : Hue m) :
    Scale f h (tariff m f) := by
  have g := mul_lt_mul_of_pos_left h.band.gap_pos pos
  have sl := mul_lt_mul_of_pos_left h.band.scale_pos pos
  have su := mul_lt_mul_of_pos_left h.band.scale_bounds.2 pos
  have mask := mul_le_mul_of_nonneg_left h.mask_bounds.2 pos.le
  have gu := mul_le_mul_of_nonneg_left h.band.gap_bounds.2 pos.le
  have fee : media f h ≤ f*(db m*c 9) := by eprice [pos,su]
  have iris : Roll.aperture f h ≤ f*(db m*c 10.5) := by eprice [pos,su]
  constructor <;> (try dsimp only [tariff])
  · eprice [pos]
  · refine le_trans ?_ (sub_le_sub_left iris _)
    eprice [pos]
  · exact iris
  · refine le_trans ?_ (sub_le_sub_left fee _)
    eprice [pos]
  · exact fee
  · eprice [sl]
  · eprice [pos,su,gu]
  · eprice [pos,su]
  · eprice [g]
  · eprice [pos,gu]
  · eprice [pos,mask]
  · eprice [pos]

variable [Zoom]

theorem linear (b : Roll m K) (h : Hue m) (y) (l u t) :
    b.penMask h y (u+t) - b.penMask h y (l+t) = b.penMask h y (u-l) := by
  simp only [Roll.penMask,Pi.add_apply,Pi.sub_apply]
  ring

theorem budget (b : Roll m K) (h : Hue m) (y) {p q : ℝ} {l}
    (soft : Price p (b.soft h)) (fix : Price p (b.fix h y))
    (pitch : Price 0 b.pitch) (v : Price q l) :
    Price (p+q) (b.penMask h y l) :=
  .add (soft.mul ((v _).add ((pitch.mul (v _)).mono (zero_add q).ge)))
    (((fix _).mul (v _)).add ((fix _).mul (v _)))

namespace Shot

variable [Flute] {i : Issue} (x : Shot i) {z : K4}

abbrev wing := i.roll.wing x.h
abbrev spindle := i.roll.spindle x.h
abbrev medium := media i.y.f x.h

theorem scale : Scale i.y.f x.h x.s.toTariff :=
  Keyway.scale x.credible.ready.f_pos _

theorem tint (z) :
    Price 0 (x.y.tint x.h (x.a z)) :=
  (show Price (0+0+0) _ from
    ((Price.smoothTransition _).mul (Price.smoothTransition _)).mul (Price.smoothTransition _)
  ) |>.mono (by norm_num)

variable [Camera] [CameraLaw] [Pen.Press] [Heads]

theorem ripples : Ripples x.spindle (i.y.f * x.h.band.scale) :=
  issue_ripples x.credible x.h

theorem lucid : Lucid x.wing x.medium := x.ripples.lucid

theorem here (hz : z ∈ x.s.D) : x.p.Here z :=
  x.ripples.center (x.mark hz) ((x.launch hz).price.mono x.scale.center)

theorem lit (hz : z ∈ x.s.D) :
    i.roll.Lit x.h (x.a z) :=
  x.lucid.lit (x.mark hz)

theorem center (hz : z ∈ x.s.D) :
    x.spindle.center (x.a z).1 = x.spindle.center x.l :=
  x.here hz

theorem drift (hz : z ∈ x.s.D) :
    x.p.drift z = i.roll.penMask x.h (x.spindle.center x.l) ((x.a z).1 - x.l) := by
  simp only [Mount.drift, Yard.psi, Yard.displacement]
  rw [show (x.y.b.spindle x.h).center (x.p.a z).1 = (x.y.b.spindle x.h).center x.p.l
    from x.center hz]
  exact linear ..

theorem drift_lifts : LiftsOn x.p.drift x.s.D := by
  have a := (x.lifts.fst.sub (.const x.l)).restrict x.s.D
  refine LiftsOn.congr ?_ (fun _ hz => (x.drift hz).symm)
  exact .add
    (.mul (.const _) (.add (a.apply _) (.mul (.const _) (a.apply _))))
    (.add (.mul (.const _) (a.apply _)) (.mul (.const _) (a.apply _)))

include x

omit [CameraLaw] in
theorem well : i.roll.Well i.y.f i.ann :=
  x.credible.receipt.well

theorem drift_price (hz : z ∈ x.s.D) :
    Price (i.y.f * x.h.band.pulse) (x.p.drift z) := by
  rw [x.drift hz]
  refine (budget _ _ _ ?_ ?_ ?_ (x.launch hz).price).mono x.scale.drift
  · rw [x.well.register.soft]
    exact (Price.mon _).mono (neg_le_neg x.scale.mask)
  · exact (x.well.marks.fix _ _).mono (neg_le_neg x.scale.fix)
  · rw [x.well.register.pitch]
    exact (Price.mon _).mono (by eprice [i.y.pos])

theorem tint_lifts :
    Lifts (fun z => x.y.tint x.h (x.a z)) :=
  ((LiftsOn.smoothTransition (.sub (.mul (.const _) (x.lifts.fst.post x.lucid.shine)) (.const _))).mul
    (LiftsOn.smoothTransition (.sub (.mul (.const _) (x.lifts.post x.lucid.canvas)) (.const _)))).mul
    (x.pass.hit_lifts.post x.cut)

theorem frame (hz : z ∈ x.s.D) : x.p.Frame i.post z where
  pin := {
    reg := x.well.register
    cotton h := by
      change 1 ≺ₖ mon (-(i.y.f * h.band.gap))
      have g := mul_pos x.well.register.pos h.band.gap_pos
      exact (high_iff_kstrict.mp (Price.one.high (neg_lt_zero.mpr g))).down
  }
  gap := x.scale.gap
  here := x.here hz
  lit := x.lit hz
  drift := x.drift_price hz

omit [Camera] [CameraLaw] [Pen.Press] [Heads] in
theorem matrix (z) :
    x.s.G z = (i.roll.gInv x.h (x.a z)).map (algebraMap K KC) := rfl

theorem gInv_price (hz : z ∈ x.s.D) :
    Price 0 (i.roll.gInv x.h (x.a z)) := by
  have a := (x.well.screen _ _ (x.lit hz)).mono
    (p := _) (q := 0) (by eprice [i.y.pos])
  simpa using a.add Price.one

theorem ticket : Ticket.Ready i.roll i.y.f x.s where
  reg := x.well.register
  bite := x.well.bite
  ink := x.well.ink
  scene := x.good
  basis := keeps_stand x.good.G (fun _ hz _ _ => ((x.gInv_price hz) _ _).ofK)
  screen hz := ⟨_, rfl, x.well.screen _ _ (x.lit hz)⟩

omit [Camera] [CameraLaw] [Pen.Press] [Heads] in
theorem watch (hz : z ∈ x.s.D) : x.p.hit z ∈ x.y.patch x.h :=
  ⟨x.enjoys,x.shutter hz,x.a z,x.mark hz,rfl⟩

theorem pad (hz : z ∈ x.s.D) :
    Bright (x.wing.chart.pad (x.p.hit z)) := by
  have a := x.lucid.lit (x.mark hz)
  exact (x.lucid.chart.pad_at a.pos).symm ▸ a

variable [ArcTheory]

theorem displacement (hz : z ∈ x.s.D) {z'} (h : z' ∈ box x.width z) :
    High x.s.p (x.p.hit z' - x.p.hit z) :=
  (x.lucid.move (x.lit hz) (x.scale.fee.trans x.good.tariff.p_lt_w.le)
    (x.move x.headroom h)).mono x.scale.width

variable [ElemTheory]

/-- Width of the entire product phase after adding the marker. -/
theorem after {d} (d_price : Price 0 (i.roll.plot x.h d))
    (pool) (hz : z ∈ x.s.D) :
    Hol (fun s =>
      KC.phase (contract (i.roll.packet x.h (x.a s)).2.2 (i.roll.money x.h pool 1 d)))
      (box (bands x.A x.s.p) z) :=
  (x.lucid.resonance x.scale.fee x.scale.tune (x.lit hz)
    (x.well.ink.money _ _ _ _ Price.one d_price)).comp
    x.reg (fun _ h => x.move (x.good.tariff.p_lt_w.le.trans x.headroom) h)

theorem reel : x.p.reel.Good i.y.f x.s where
  ready := x.ticket
  script := x.well.script
  copy := ⟨_,x.credible.receipt.copy⟩
  n_eq := rfl
  screen _ := x.matrix _
  cp := sub_le_sub_left x.scale.cp _
  cn := x.scale.cn
  here := x.here
  lit := x.lit
  lifts := x.lifts
  reg {_} := x.reg
  dif := x.dif
  scope _ := fun _ hy =>
    (x.move x.headroom (box_anti x.width_solo hy)).mono x.scale.iris
  resonance pool _ h z hz := by
    refine (x.after h pool hz).mono (box_anti (fun j => ?_))
    unfold Solo.rate
    split
    · subst j; exact le_rfl
    · exact (bands_same j ‹_›).trans (x.width_h j ‹_›)

theorem setup : x.p.SetUp i.post x.s where
  frame := x.frame
  reel := x.reel
  tint := x.tint_lifts.restrict _
  tint_price _ := x.tint _
  drift := x.drift_lifts

theorem playback {a : K → K4} (hz : z ∈ x.s.D)
    (arc : Arc a) (path : Set.MapsTo a delta (box x.width z)) :
    x.p.Playback a where
  watch h := x.watch (x.r.stable hz (path h))
  pad h := x.pad (x.r.stable hz (path h))
  lit h := x.lit (x.r.stable hz (path h))
  arc := x.hit hz arc path
  move := by
    change Set.MapsTo _ _ (disc x.s.p _)
    rw [disc_eq (mem_disc.mpr (x.displacement hz (path zero_mem_delta)))]
    exact fun _ h => x.displacement hz (path h)
  chord g _ ht := by
    unfold Reel.chord
    by_cases k : solo g.pool
    · simp only [ite_eq_left k]
      exact Arc.const _
    · simp only [ite_eq_right k]
      exact x.after (x.reel.bill ht) g.pool hz arc
        (path.mono_right (box_anti (bands_le x.good.tariff.p_lt_w.le)))
  fee := by
    change i.y.f * (db i.menu * 10^6) ≤ i.y.f * (db i.menu * c 9)
    eprice [i.y.pos]
  bite := x.well.bite
  balance := x.well.ink.balanced
  xi := x.xi

theorem room : x.p.Room i.post where
  setup := x.setup
  playback := x.playback
  mark := x.mark
  cost := x.width_solo
  jac := x.jac
  jac_price := ⟨_,fun _ => x.jac_price⟩

/-- All geometry of the film pose needed for Keyway's explicit transaction. -/
theorem bright : x.screen.Bright where
  credible := x.credible
  skin := rfl
  gallery := x.gallery
  scene := rfl
  pass := x.pass
  cost := rfl
  ready := x.ready
  room := x.room
  motion hz h := (x.displacement hz h).price.mono x.good.tariff.p_pos.le

end Shot

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Keyway
