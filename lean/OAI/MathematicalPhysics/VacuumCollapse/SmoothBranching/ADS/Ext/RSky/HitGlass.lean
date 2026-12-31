module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.HitDock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.CartMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Prices
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Through the legacy chart

Finish `WindowTheory` and also record two facts about the homogeneous
cones through the chart, for use in making deposits after a release:

* the labels are determined up to angular deck;
* local arcs can be recovered, disc for disc.

Thus while the deposition will affect an *entire* graph on a static
plate, not just the great circles, we will need a controlled inverse
only over this footprint.

We are working in the mixed normalizations of ADS `roptic`. All the
claims here concern polar and Cartesian positions on the reference side
of the plate; in particular charged widths are for that reference frame.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith
open ZoomCalc G Harbor Set
open ZoomCalc.Cart (size)
open scoped FastAdd CourseInstances

section
variable [Zoom]

namespace Layout
open Plate
variable {r : ℝ} {z : Pt K}

/-- Ready to go Cartesian. -/
structure SetSail (z : TS K) : Prop where
  belt : z.pt ∈ phaseBelt
  band : z.pt ∈ Plate.band

namespace SetSail
variable [CartTheory] [CartMore] {u : TS K} (hu : SetSail u)
include hu

omit [CartMore] in
theorem here : u.cart ∈ Plate.band := (CartTheory.laws.band _ hu.belt).mpr hu.band

omit [CartTheory] in
theorem price {v} (h : v ∈ disc 0 u) (k : Price r (v-u)) :
    Price r (v.cart-u.cart) :=
  CartMore.price _ hu.belt (mem_band.mp hu.band).price _ (pt_disc h) _ (pt_delta k)

omit [CartTheory] in
theorem near (hr : 0 ≤ r) : MapsTo TS.cart (disc r u) (disc r u.cart) := by
  intro _ h
  have k := disc_anti hr h
  obtain ⟨p, l, f⟩ := h
  exact ⟨p, l, hu.price k f⟩

omit [CartMore] in
theorem hol : Hol TS.cart (disc 0 u) :=
  fun _ h m => CartTheory.laws.hol _ hu.belt (pt_arc h) (pt_disc.comp m)

/-- Section through `u`, hol on disc zero; near on all narrower discs. -/
theorem land :
    ∃ f : Pt K → TS K, Hol f (disc 0 u.cart) ∧
      (∀ p, 0 ≤ p → MapsTo f (disc p u.cart) (disc p u)) ∧
      ∀ z ∈ disc 0 u.cart, (f z).cart = z := by
  let a := u.pt.1 1
  obtain ⟨g, e, y⟩ := CartMore.center _ hu.belt
  refine ⟨fun z => toTS (toPolar a z), ?_, ?_, ?_⟩
  · intro _ h m
    have k := CartTheory.laws.inv_hol _ g ((Arc.const a).pair h)
      (fun _ ht => (mem_disc.mp mem_disc_self).pair (mem_disc.mp (m ht)))
    exact ts_arc k
  · intro p hp z hz
    have h : toPolar a z ∈ disc p (toPolar a u.cart) := by
      have k := disc_anti hp hz
      obtain ⟨q, l, f⟩ := hz
      exact ⟨q, l, CartMore.priceInv _ _ g (mem_band.mp hu.here).price _ k _ f⟩
    rw [show toPolar a u.cart = _ from e] at h
    simpa only [TS.toTS_pt] using ts_disc h
  · intro z hz
    rw [TS.cart, pt_toTS]
    exact y z hz

end SetSail

theorem length_smul {a : K} (h : 0 ≤ a) (v : KV 3) :
    Hall.length (a • v) = a * Hall.length v := by
  change K.sqrt _ = a * K.sqrt _
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← sq, K.sqrt_mul (sq_nonneg _), K.sqrt_sq h]

theorem zoom_length {a : K} (h : 0 ≤ a) (z : Pt K) :
    Hall.length (zoom a z).2 = a * Hall.length z.2 :=
  length_smul h z.2

theorem zoom_cancel {a : K} (h : a ≠ 0) (z : Pt K) : zoom a⁻¹ (zoom a z) = z := by
  rw [← zoom_mul, inv_mul_cancel₀ h, zoom_one]

theorem zoom_inv {a : K} (h : a ≠ 0) (z : Pt K) : zoom a (zoom a⁻¹ z) = z := by
  rw [← zoom_mul, mul_inv_cancel₀ h, zoom_one]

theorem zoom_arc {a : K → K} {f : K → Pt K} (ha : Arc a) (hf : Arc f) :
    Arc (fun t => zoom (a t) (f t)) :=
  hf.fst.pair (ha.smul hf.snd)

theorem zoom_disc {a : K} (ha : Price 0 a) :
    MapsTo (zoom a) (disc r z) (disc r (zoom a z)) := by
  intro y h
  have k : High r (a • y.2 - a • z.2) := by
    rw [← smul_sub]
    exact (ha.smul_high (mem_disc.mp h).snd).mono (zero_add _).ge
  exact (mem_disc.mp h).fst.pair k

theorem cart_fiber [CartMore] {u v : TS K} (hu : u.pt ∈ phaseBelt)
    (hv : v.pt ∈ phaseBelt) (h : u.cart = v.cart) :
    ∃ φ : K, IntK (φ/(2*K.pi)) ∧ v = Lens.send u 0 φ := by
  obtain ⟨φ, k, e⟩ := CartMore.deck _ _ hu hv h
  refine ⟨φ, k, ?_⟩
  rw [← v.toTS_pt, ← (Lens.send ..).toTS_pt, e, send_pt, Plate.shift,
      Pi.single_zero, add_zero]

end Layout

/-! Deck on cylinder. -/

def byLabel (h : Label K) (z : Cylinder K) : Cylinder K := (z.1+h, z.2)

theorem byLabel_zero (z : Cylinder K) : byLabel 0 z = z :=
  Prod.ext (add_zero z.1) rfl

theorem byLabel_add (h k : Label K) (z : Cylinder K) :
    byLabel (h+k) z = byLabel k (byLabel h z) :=
  Prod.ext (add_assoc z.1 _ _).symm rfl

structure DeckLabel (h : Label K) : Prop where
  c : h.c = 0
  v : h.v = 0
  t : h.t = 0
  θ : IntK (h.θ/(2*K.pi))
  ψ : IntK (h.ψ/(2*K.pi))

namespace DeckLabel
variable {h k : Label K}

theorem add (H : DeckLabel h) (J : DeckLabel k) : DeckLabel (h+k) where
  c := show h.c+k.c=0 from by rw [H.c, J.c, add_zero]
  v := show h.v+k.v=0 from by rw [H.v, J.v, add_zero]
  t := show h.t+k.t=0 from by rw [H.t, J.t, add_zero]
  θ := show IntK ((h.θ+k.θ)/_) from by rw [add_div]; exact H.θ.add J.θ
  ψ := show IntK ((h.ψ+k.ψ)/_) from by rw [add_div]; exact H.ψ.add J.ψ

theorem turn [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
    (a : Wave) (H : DeckLabel h) : a.Turn h :=
  ⟨H.c, H.θ, H.ψ, H.v, by rw [H.t, zero_div]; exact IntK.zero⟩

theorem fiber [TrackTheory] {z y : Rolls K} (hz : z ∈ Track.belt) (hy : y ∈ Track.belt)
    (hv : z.1.1.v = y.1.1.v) (he : track z = track y) :
    z.2 = y.2 ∧ ∃ h, DeckLabel h ∧ z.1 = byLabel h y.1 := by
  obtain ⟨i, n, c, t, g, d⟩ := TrackTheory.laws.fibers _ _ hz hy he
  exact ⟨i, z.1.1-y.1.1, ⟨sub_eq_zero.mpr c, sub_eq_zero.mpr hv, sub_eq_zero.mpr t, d,
    show IntK ((z.1.1.ψ-y.1.1.ψ)/_) from g.symm ▸ d⟩,
    Prod.ext (add_sub_cancel ..).symm n⟩

end DeckLabel

namespace Wave
open Layout
variable [Request] [Design] [Forecast] [Block]

theorem tube_byLabel {a : Wave} {z : Cylinder K} (hz : z ∈ a.tube) {h : Label K} (hc : h.c = 0) :
    byLabel h z ∈ a.tube := by
  obtain ⟨x, c, n, d⟩ := hz
  refine ⟨byLabel h x, ?_, n, ?_⟩
  · change x.1.c + h.c ∈ _
    rwa [hc, add_zero]
  · apply mem_disc.mpr
    rw [show byLabel h z - byLabel h x = z - x from Prod.ext (add_sub_add_right_eq_sub _ _ _) rfl]
    exact mem_disc.mp d

variable {a : Wave}

theorem Picture.sail {c i y} (h : a.Picture c i y) (s : a.Steps) :
    SetSail y := ⟨h.belt s, h.band s⟩

variable [Bell] [AlmanacTables]

namespace Opening
variable [GenericTheory] {b : Lens K} (o : a.Opening b)
include o

theorem sail {z} (hz : z ∈ a.tube) :
    SetSail (a.surface b z) := (o.portrait hz).sail o.toSteps

theorem scene [CartTheory] [CartMore] [AxK.Theory] {z} (hz : z ∈ a.tube) :
    a.Scene z.1.c (a.surface b z) := by
  have p := o.portrait hz
  have s := o.toSteps
  refine ⟨p.belt s, p.dom s, p.toPitch.lat.trans (by karith), p.band s, p.away s, p.localized s, ?_⟩
  obtain ⟨f, _, m, r⟩ := (o.sail hz).land
  intro w hw
  rw [← r w (disc_anti s.mist hw)]
  exact (o.picture_near hz (m _ s.mist hw)).localized s

end Opening

variable [Legacy]

omit [AlmanacTables] in
theorem polar_eq (a : Wave) (z : Cylinder K) :
    a.polar z = a.turnLens a.p.lens z.1.v (unitTrack z) :=
  a.surface_eq ..

namespace Opening
variable [GenericTheory] {z y : Cylinder K} (o : a.Opening a.p.lens)
include o

theorem sail_polar (hz : z ∈ a.tube) : SetSail (a.polar z) := o.sail hz

theorem length [CartTheory] (hz : z ∈ a.tube) :
    Hall.length (a.point z).2 ∈ Icc 0.3 0.4 :=
  (o.portrait hz).length o.toSteps rfl

theorem rise_polar (hy : y ∈ a.tube) {m : K} (hm : m ∈ Icc 0.2 5) :
    a.turnLens a.p.lens y.1.v (track (y, m)) = (a.polar y).rise m := by
  have k := (o.toSteps.course hy hm).dock
  rw [track_rise] at k ⊢
  rw [o.rise _ (lt_of_lt_of_le (by karith) hm.1) (o.toSteps.unit_in hy).dock k, polar_eq]

variable [ArcTheory] [IntegrationTheory] [TrackTheory]

theorem polar_fiber (hz : z ∈ a.tube) (hy : y ∈ a.tube) (hv : z.1.v = y.1.v)
    {m : K} (hm : m ∈ Icc 0.2 5) (h : a.polar z = (a.polar y).rise m) :
    1 = m ∧ ∃ d, DeckLabel d ∧ z = byLabel d y := by
  have s := o.toSteps
  rw [← o.rise_polar hy hm, polar_eq, hv] at h
  have e := o.injective _ (s.unit_in hz).dock (s.course hy hm).dock h
  exact DeckLabel.fiber (s.belt hz) (s.rolls hy ⟨le_trans (by karith) hm.1, hm.2.trans (by karith)⟩) hv e

variable [CartTheory] [CartMore]

theorem cart_fiber (w : a.Window) (hz : z ∈ a.tube) (hy : y ∈ a.tube) (hv : z.1.v = y.1.v)
    {m : K} (hm : m ∈ Icc 0.2 5) (h : a.point z = Plate.zoom m (a.point y)) :
    1 = m ∧ ∃ d, DeckLabel d ∧ z = byLabel d y := by
  change (a.polar z).cart = Plate.zoom m (a.polar y).cart at h
  rw [← toCart_rise] at h
  have k : ((a.polar y).rise m).pt ∈ phaseBelt := (o.sail_polar hy).belt
  obtain ⟨φ, n, e⟩ := Layout.cart_fiber k (o.sail_polar hz).belt h.symm
  let d : Label K := (0, 0, (0, φ), 0)
  have hd : DeckLabel d := ⟨rfl, rfl, rfl, show IntK (0/_) from by rw [zero_div]; exact IntK.zero, n⟩
  have g : a.polar (byLabel d y) = Lens.send (a.polar y) 0 (φ-0) :=
    (w.turn _ hy d (hd.turn a)).1.polar
  rw [sub_zero] at g
  have k : a.polar z = (a.polar (byLabel d y)).rise m := by rw [e, g]; rfl
  obtain ⟨p, l, hl, g⟩ := o.polar_fiber hz (tube_byLabel hy hd.c) (hv.trans (add_zero _).symm) hm k
  exact ⟨p, d+l, hd.add hl, g.trans (byLabel_add ..).symm⟩

theorem fibers (w : a.Window) (hz : z ∈ a.tube) (hy : y ∈ a.tube) (hv : z.1.v = y.1.v)
    {i j : K} (hi : 0 < i) (hj : 0 < j) (h : Plate.zoom i (a.point z) = Plate.zoom j (a.point y)) :
    i = j ∧ ∃ d, DeckLabel d ∧ z = byLabel d y := by
  let m := i⁻¹*j
  have hm : 0 ≤ m := mul_nonneg (inv_nonneg.mpr hi.le) hj.le
  have e : a.point z = Plate.zoom m (a.point y) := by
    rw [Plate.zoom_mul, ← h, zoom_cancel hi.ne']
  have f := zoom_length hm (a.point y)
  rw [← e] at f
  have l := mul_le_mul_of_nonneg_left (o.length hy).1 hm
  have u := mul_le_mul_of_nonneg_left (o.length hy).2 hm
  have k : m ∈ Icc 0.2 5 :=
    ⟨by karith [(o.length hz).1, f, u], by karith [(o.length hz).2, f, l]⟩
  obtain ⟨r, d⟩ := o.cart_fiber w hz hy hv k e
  exact ⟨(inv_mul_eq_one₀ hi.ne').mp r.symm, d⟩

end Opening
end Wave

/-! Lifting arcs through the cone chart. -/

def passive (z : Rolls K) (v : K) : Rolls K :=
  ((z.1.1.atV v, z.1.2), z.2)

theorem passive_twice (z : Rolls K) (v : K) : passive (passive z v) z.1.1.v = z := rfl

theorem track_passive (z : Rolls K) (v : K) : track (passive z v) = track z := rfl

theorem arc_passive {z : K → Rolls K} {v : K → K} (hz : Arc z) (hv : Arc v) :
    Arc (fun t => passive (z t) (v t)) := by
  have x := hz.fst.fst
  exact ((x.fst.pair (hv.pair x.snd.snd)).pair hz.fst.snd).pair hz.snd

theorem near_passive {z y : Rolls K} {u v : K} {r : ℝ} (h : y ∈ disc r z) (g : u ∈ disc r v) :
    passive y u ∈ disc r (passive z v) := by
  have b := mem_disc.mp h
  have x := b.fst.fst
  exact ((x.fst.pair ((mem_disc.mp g).pair x.snd.snd)).pair b.fst.snd).pair b.snd

theorem track_lift_arc [TrackTheory] {z : Rolls K} (hz : z ∈ Track.belt) {r : ℝ} (hr : 0 ≤ r)
    {v : K → K} {f : K → TS K} (hv : Arc v) (hf : Arc f)
    (mv : MapsTo v delta (disc r z.1.1.v)) (mf : MapsTo f delta (disc r (track z))) :
    ∃ y, Arc y ∧ MapsTo y delta (disc r z) ∧ ∀ t ∈ delta, track (y t) = f t ∧ (y t).1.1.v = v t := by
  obtain ⟨g, e⟩ := TrackTheory.laws.center (passive z 0) hz rfl
  rw [track_passive] at g e
  have m := mf.mono_right (disc_anti hr)
  refine ⟨_, arc_passive (TrackTheory.laws.back_hol _ _ g hf m) hv, ?_, ?_⟩
  · intro t ht
    have k := TrackTheory.laws.back_disc _ _ g r hr (mf ht)
    rw [e] at k
    have h := near_passive k (mv ht)
    rwa [passive_twice] at h
  · intro t ht
    exact ⟨TrackTheory.laws.right _ _ g _ (m ht), rfl⟩

theorem near_unit {r : ℝ} (hr : 0 ≤ r) {m : K} (h : m ∈ disc r 1) :
    m ∈ Icc 0.2 5 := by
  have k : |m-1| < 0.001 := Track.high_lt (disc_anti hr h)
  exact ⟨by karith [abs_lt.mp k], by karith [abs_lt.mp k]⟩

namespace Wave.Opening
open Layout
variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables] [Legacy]
variable [GenericTheory] [ArcTheory] [IntegrationTheory] [TrackTheory]
variable {a : Wave} (o : a.Opening a.p.lens) {z : Cylinder K} {r : ℝ}
include o

theorem arc_polar (hz : z ∈ a.tube) (hr : r ∈ Icc a.mist (a.w 400))
    {v : K → K} {f : K → TS K} (hv : Arc v) (hf : Arc f)
    (mv : MapsTo v delta (disc r z.1.v)) (mf : MapsTo f delta (disc r (a.polar z))) :
    ∃ y m, Arc y ∧ Arc m ∧ MapsTo y delta (disc r z) ∧ MapsTo m delta (disc r 1) ∧
      ∀ t ∈ delta, (y t).1.v = v t ∧ (a.polar (y t)).rise (m t) = f t := by
  rw [polar_eq] at mf
  obtain ⟨x, hx, mx, ex⟩ := o.recover (o.toSteps.unit_in hz) hr hv hf mv mf
  have k := o.toSteps.mist.trans hr.1
  obtain ⟨y, hy, my, ey⟩ := track_lift_arc (o.toSteps.belt hz) k hv hx mv mx
  refine ⟨_, _, hy.fst, hy.snd, fun _ ht => (mem_disc.mp (my ht)).fst,
    fun _ ht => (mem_disc.mp (my ht)).snd, ?_⟩
  intro t ht
  obtain ⟨e, g⟩ := ey t ht
  have h := mem_disc.mp (my ht)
  refine ⟨g, ?_⟩
  have hy' := tube_near hz (y := (y t).1) (disc_anti hr.1 h.fst)
  rw [← ex t ht, ← e, ← g]
  exact (o.rise_polar hy' (near_unit k h.snd)).symm

variable [CartTheory] [CartMore]

theorem arc_point (hz : z ∈ a.tube) (hr : r ∈ Icc a.mist (a.w 400))
    {v : K → K} {f : K → Plate.Pt K} (hv : Arc v) (hf : Arc f)
    (mv : MapsTo v delta (disc r z.1.v)) (mf : MapsTo f delta (disc r (a.point z))) :
    ∃ y m, Arc y ∧ Arc m ∧ MapsTo y delta (disc r z) ∧ MapsTo m delta (disc r 1) ∧
      ∀ t ∈ delta, (y t).1.v = v t ∧ Plate.zoom (m t) (a.point (y t)) = f t := by
  obtain ⟨u, gu, mu, eu⟩ := (o.sail_polar hz).land
  have k := o.toSteps.mist.trans hr.1
  have mf' := mf.mono_right (disc_anti k)
  obtain ⟨y, m, hy, hm, my, mm, e⟩ := o.arc_polar hz hr hv (gu hf mf') mv ((mu _ k).comp mf)
  refine ⟨y, m, hy, hm, my, mm, fun t ht => ⟨(e t ht).1, ?_⟩⟩
  rw [point, ← toCart_rise, (e t ht).2, eu _ (mf' ht)]

theorem arc_zoom (hz : z ∈ a.tube) (hr : r ∈ Icc a.mist (a.w 400)) {i : K}
    (hi : 0 < i) (ei : ExactPrice 0 i)
    {v : K → K} {f : K → Plate.Pt K} (hv : Arc v) (hf : Arc f)
    (mv : MapsTo v delta (disc r z.1.v)) (mf : MapsTo f delta (disc r (Plate.zoom i (a.point z)))) :
    ∃ y j, Arc y ∧ Arc j ∧ MapsTo y delta (disc r z) ∧
      ∀ t ∈ delta, 0 < j t ∧ (y t).1.v = v t ∧ Plate.zoom (j t) (a.point (y t)) = f t := by
  have k : Price 0 i⁻¹ := ei.inv.price.mono (by rw [neg_zero])
  have g := (zoom_disc k).comp mf
  rw [zoom_cancel hi.ne'] at g
  obtain ⟨y, m, hy, hm, my, mm, e⟩ := o.arc_point hz hr hv (zoom_arc (.const _) hf) mv g
  refine ⟨_, _, hy, (Arc.const i).mul hm, my, ?_⟩
  intro t ht
  have u := (near_unit (o.toSteps.mist.trans hr.1) (mm ht)).1
  refine ⟨mul_pos hi (by karith [u]), (e t ht).1, ?_⟩
  rw [Plate.zoom_mul, (e t ht).2, zoom_inv hi.ne']

end Wave.Opening

/-! Send, wind, compare. -/

def FullTurn (φ : K) := IntK (φ/(2*K.pi))

theorem FullTurn.zero : FullTurn 0 := by simp [FullTurn]

theorem FullTurn.sub {φ ψ : K} (h : FullTurn φ) (g : FullTurn ψ) :
    FullTurn (φ-ψ) := by
  rw [FullTurn, sub_div]
  exact IntK.sub h g

theorem FullTurn.witness {φ : K} (h : FullTurn φ) :
    ∃ i, IntK i ∧ 2*K.pi*i = φ :=
  ⟨_, h, mul_div_cancel₀ _ (mul_ne_zero (by karith) K.pi_pos.ne')⟩

namespace Wave
open Layout
variable [Request] [Design] [Forecast] [Block] [Bell]

theorem deck_train [TrackTheory] (a : Wave) (z : Cylinder K) {h : Label K}
    (hc : h.c = 0) (ht : FullTurn h.θ) :
    a.train (byLabel h z) = Lens.send (a.train z) (a.clock h) (h.ψ-h.θ) := by
  have ec : (z.1+h).c = z.1.c := show z.1.c + h.c = _ from by rw [hc, add_zero]
  have et : a.clock (z.1+h) - a.clock z.1 = a.clock h := by
    change z.1.t + h.t + a.shift (z.1.v + h.v) - (z.1.t + a.shift z.1.v) = h.t + a.shift h.v
    rw [shift_additive, add_add_add_comm, add_sub_cancel_left]
  let r (x : Label K) := x.atT (a.clock x)
  -- Use the deck law at these legacy times.
  have θ : (r (z.1+h)).θ - (r z.1).θ = h.θ := add_sub_cancel_left ..
  have ψ : (r (z.1+h)).ψ - (r z.1).ψ = h.ψ := add_sub_cancel_left ..
  have k := TrackTheory.laws.deck (r z.1) (r (z.1+h)) z.2 1 ec (by rw [θ]; exact ht)
  rw [θ, ψ, show (r (z.1+h)).t - (r z.1).t = _ from et] at k
  exact k

theorem foot_base (a : Wave) (x : Label K) : (a.base x).foot = a.base x :=
  TS.same rfl rfl (add_zero _).symm rfl rfl (mul_zero _).symm rfl

variable [AlmanacTables]

namespace Opening
variable [GenericTheory] [TrackTheory] {a : Wave} {b : Lens K} (o : a.Opening b)
include o

omit [TrackTheory] in
theorem lies {z} (hz : z ∈ a.tube) : a.train z ∈ a.p.tube :=
  o.toSteps.lies (o.toSteps.train_inside hz).dock

theorem incline {z} (hz : z ∈ a.tube) : (a.train z).c = z.1.c :=
  TrackTheory.laws.c _ (o.toSteps.train_belt hz)

variable [CartTheory] [AxK.Theory] {h : Label K} {z : Cylinder K}

theorem sends (hz : z ∈ a.tube) (hc : h.c = 0) (ht : FullTurn h.θ)
    {φ : K} (e : h.ψ - h.θ = φ)
    (g : b.shift (Lens.send (a.train z) (a.clock h) φ) = b.shift (a.train z)) :
    Sends (a.surface b z) (a.surface b (byLabel h z)) h.t φ ∧
    b.sigma (a.train (byLabel h z)) = b.sigma (a.train z) := by
  obtain ⟨l, r⟩ := send_lens g z.1.t h.t
  unfold surface
  rw [deck_train a z hc ht, e]
  exact ⟨Layout.sends ((o.portrait hz).dom o.toSteps) l, r⟩

theorem sends_period (hz : z ∈ a.tube) (hc : h.c = 0) (ht : FullTurn h.θ)
    (hp : FullTurn h.ψ) (g : a.p.Time (a.clock h)) :
    Sends (a.surface b z) (a.surface b (byLabel h z)) h.t (h.ψ-h.θ) ∧
    b.sigma (a.train (byLabel h z)) = b.sigma (a.train z) := by
  apply o.sends hz hc ht rfl
  obtain ⟨i, k, e⟩ := (hp.sub ht).witness
  rw [← e]
  exact o.worthy.periods _ (o.lies hz) _ _ g k

theorem sends_axis (hz : z ∈ a.tube) (hc : h.c = 0) (ht : h.θ = 0)
    (g : ∀ t φ, b.shift (Lens.send (a.train z) t φ) = b.shift (a.train z)) :
    Sends (a.surface b z) (a.surface b (byLabel h z)) h.t h.ψ ∧
    b.sigma (a.train (byLabel h z)) = b.sigma (a.train z) :=
  o.sends hz hc (by rw [ht]; exact FullTurn.zero) (by rw [ht, sub_zero]) (g ..)

end Opening

variable [Legacy] [GenericTheory] [TrackTheory]
variable [CartTheory] [CartMore] [AxK.Theory] [ArcTheory] [IntegrationTheory]

theorem Opening.window [Morn] [Shed] {a : Wave} (o : a.Opening a.p.lens) (ha : a.Valid)
    (loop : ∀ h, a.Loop h → a.p.Time (a.clock h))
    (turn : ∀ h, a.Turn h → a.p.Time (a.clock h)) : a.Window where
  lies _ hz := o.lies hz
  c _ hz := o.incline hz
  I _ hz := TrackTheory.laws.I _ (o.toSteps.train_belt hz)
  L _ hz := TrackTheory.laws.L _ (o.toSteps.train_belt hz)
  foot := foot_base a
  sin _ hz := TrackTheory.laws.sin _ (o.toSteps.train_belt hz)
  py z hz := by
    have k : (a.train z).2.2 2 =
        1 * (span z.1.c * K.cos z.1.θ) / K.cos ((a.train z).2.1 2) :=
      TrackTheory.laws.py _ (o.toSteps.train_belt hz)
    rwa [one_mul] at k
  scene _ hz := o.scene hz
  train := Paid.mk o.toSteps.train_lift (fun _ hz =>
    (o.toSteps.train_hol hz).mono (disc_anti o.toSteps.mist))
  sigma := Paid.mk o.lift_train_base.fst (fun _ hz _ f m => (o.hol_train_base hz f m).fst)
  polar := Paid.mk o.lift_surface (fun _ => o.hol_surface)
  disc_point _ hz _ hr :=
    ((o.sail hz).near (o.toSteps.mist.trans hr.1)).comp (o.near_surface hz hr)
  point := Paid.mk
    (CartTheory.laws.lifts.comp (pt_lift o.lift_surface) (fun _ hz => (o.sail hz).belt))
    (fun _ hz _ f m => (o.sail hz).hol (o.hol_surface hz f m)
      (((o.near_surface hz ⟨le_rfl, o.wide400⟩).comp m).mono_right (disc_anti o.toSteps.mist)))
  loop _ hz _ g := o.sends_period hz g.c g.θ g.ψ (loop _ g)
  turn _ hz _ g := o.sends_period hz g.c g.θ g.ψ (turn _ g)
  axis _ hz l _ hc ht := o.sends_axis hz hc ht (ha.optic.low _ (o.lies hz)
    (by rwa [o.incline hz]))

end Wave
end

variable [Request] [Design] [Forecast] [Block] [Bell] [AlmanacTables]
variable [Morn] [Shed] [Legacy]

namespace Wave

theorem Opening.broad [GenericTheory] [TrackTheory] [CartTheory] [CartMore] [AxK.Theory]
    [Legacy.Begin] {a : Wave} (o : a.Opening Legacy.static) (hp : a.p = standard)
    (q : (0 : ℝ) < 0.69 * s 800) :
    a.WindowDay := by
  have lies {z} (hz : z ∈ a.tube) : a.train z ∈ standard.tube := by
    rw [← hp]; exact o.lies hz
  have close {z} (hz : z ∈ a.tube) :
      Price (0.69 * s 800) (a.p.lens.base (a.train z) - Legacy.static.base (a.train z)) := by
    rw [hp]; exact (Legacy.Begin.base _ (lies hz)).2
  have polar {z} (hz : z ∈ a.tube) :
      Price (0.69 * s 800) (a.polar z - a.staticPolar z) :=
    ⟨show Price _ (z.1.t-z.1.t) by rw [sub_self]; exact Price.zero, (close hz).snd⟩
  refine
    { scene := fun _ hz => o.scene hz
      sends := fun _ hz _ hc ht => o.sends_axis hz hc ht (Legacy.Begin.base _ (lies hz)).1
      sigma := fun _ hz => (close hz).fst
      polar := fun _ hz => polar hz
      point := fun _ hz => (o.sail hz).price ((polar hz).high q) (polar hz)
      day := ?_ }
  intro z hz
  have p := o.portrait hz
  have s := o.toSteps
  refine ⟨p.toPitch.lat.trans (by karith), ?_⟩
  have e : a.p.s = T.sZ := by rw [hp]; exact T.sZ_reads.of_eq
  rw [← e]
  let r := (a.surface Legacy.static z).2.1 1
  change (r-3)/a.p.s ∈ _
  have d : |r - 3 - a.p.s * z.1.c| ≤ 3 * (a.p.s * a.d 290) := p.r
  have u := mul_le_mul_of_nonneg_left s.tiny s.pos.le
  obtain ⟨l, h⟩ := s.label hz
  have l := mul_le_mul_of_nonneg_left l s.pos.le
  have h := mul_le_mul_of_nonneg_left h s.pos.le
  exact ⟨(le_div_iff₀ s.pos).mpr (by karith [abs_le.mp d, l, u, s.pos]),
    (div_le_iff₀ s.pos).mpr (by karith [abs_le.mp d, h, u, s.pos])⟩

/-! Calendar economics for opening the window. -/

namespace Valid

variable [Zoom] {a : Wave}

section
open scoped KSolve ZoomCalc.KGrow
variable (h : a.Valid)
include h

theorem x_narrow : a.y.X⁻¹ ≤ a.d 790 := by
  kgrow [h.X.price, (h.dp 790).pos, (h.dp 790).low, h.ladder.2.1]

theorem mist_narrow : mon a.mist ≤ a.d 790 := by
  kgrow [(h.dp 790).pos, (h.dp 790).low, h.ladder.2.1, a.y.pos]

theorem steps : a.Steps where
  pos := h.ps.pos
  less := by
    rw [h.s_eq, h.d_eq]
    ksolve (dial := h.small) []
  tiny := by
    rw [h.d_eq]
    ksolve (dial := h.small) []
  mist := by eprice [a.y.pos]
  narrow := h.mist_narrow.trans (by
    rw [depth, h.s_eq, h.d_eq, h.d_eq]
    ksolve (dial := h.small) [])
  shift := by
    rw [h.d_eq, h.d_eq]
    ksolve (dial := h.small) []
  dif := by
    rw [h.d_eq]
    ksolve (dial := h.small) []
  signal := by
    rw [h.d_eq, h.d_eq]
    ksolve (dial := h.small) []
  normal := by
    rw [depth, h.s_eq, h.d_eq, h.d_eq]
    ksolve (dial := h.small) []

theorem first_dw (hy : a.y.age = 0) : a.p.dw = 1 :=
  h.short (by unfold Wave.short; rw [hy]; decide)

theorem first_small (hy : a.y.age = 0) : a.w 400 < 0.001 * s 800 := by
  unfold Wave.w
  rw [h.x_first hy]
  eprice []

theorem fee_base : a.p.w ≤ a.mist ∧ 2 * a.p.w ≤ a.mist ∧ a.p.delay ≤ a.mist := by
  unfold Port.w Port.delay Harbor.width
  eprice [h.dw, h.ladder.2.1]

theorem toOpening {b : Lens K} (w : b.Worthy a.p)
    (d : a.y.age = 0 → ∀ z ∈ a.p.tube, ∀ t : K,
      b.shift (Lens.send z t 0) ∈ disc (a.w 400) (b.shift z)) :
    a.Opening b where
  toSteps := h.steps
  worthy := w
  fee c := by
    rw [Port.fee]
    split
    · exact h.fee_base.1
    exact h.fee_base.2.1
  delay := h.fee_base.2.2
  wide400 := by eprice [a.y.pos]
  drift := d

theorem opening [GenericTheory] : a.Opening a.p.lens := by
  apply h.toOpening h.optic.worthy
  intro hy z hz t
  have p := h.pow (1.9 * s 800)
  rw [h.first_dw hy, one_mul] at p
  apply mem_disc.mpr
  apply Cart.high_size.mp
  have k : a.w 400 < 1.9 * s 800 := by eprice [h.first_small hy]
  kgrow [k, p.price, h.optic.variation z hz t 0, Cart.size_nonneg (a.p.lens.shift (Lens.send z t 0) -
      a.p.lens.shift z)]

end
end Valid

theorem Valid.openingDay [Legacy.Begin] {a : Wave} (h : a.Valid) (hp : a.p = standard) :
    a.Opening Legacy.static := by
  apply h.toOpening (by rw [hp]; exact Legacy.Begin.worthy)
  intro _ z hz t
  rw [hp] at hz
  rw [(Legacy.Begin.base _ hz).1]
  exact mem_disc_self

end Wave

theorem windowTheory [Legacy.Begin] [GenericTheory] [TrackTheory] [CartTheory] [CartMore]
    [AxK.Theory] [ArcTheory] [IntegrationTheory] : WindowTheory where
  glass a h := h.opening.window h (fun _ => h.loop_time) (fun _ ht => by
    rw [Wave.clock, ht.v, a.shift_zero, add_zero]
    exact h.turn_time ht)
  day _ h _ hp := (h.openingDay hp).broad hp (by eprice [])

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.RSky.windowTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky
