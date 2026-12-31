module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor.Hub
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RGeometryGlideGlacierKinematics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.GlacierPass
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.DGeoMeasure
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportRegistry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths

/-!
# Glider planning room

See ADS rgeo. Parameters and geometry estimates for the nominal
glider transport. The width for incidence repair is generous:
we can afford smoothing at a price larger than geometric costs,
even the price of a full aperture, but the tube used to certify
travel and the angle of exemption must be much wider.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor

set_option autoImplicit false

@[expose] public section
open scoped ZoomCalc.Fast.Table ZoomCalc.Fast
noncomputable section

open scoped ZoomCalc.KGrow KArith

open ZoomCalc Set DSL Geod Silo T.Glide
open ZoomCalc.Cart (size)

/-! ### Price comparisons -/

section
variable [Zoom] {p q : ℝ} {a b : K}

/-- Unit for inexact comparisons by real constants. -/
private theorem big : Price 0 (1e100 : K) := by
  rw [← Rat.cast_ofScientific, ← map_ratCast K.real]
  exact Price.real _

theorem small_abs (h : Price p a) (l : Low q b) (hb : 0 ≤ b) (e : q < p) :
    |a| ≤ 1e-100 * b := by
  have k := ((big.mul h.abs).high (by rwa [zero_add])).abs_lt l
  rw [abs_of_nonneg hb] at k
  karith [k, le_abs_self (1e100 * |a|)]

theorem small_le (h : Price p a) (l : Low q b) (hb : 0 ≤ b) (e : q < p) :
    a ≤ b := by
  karith [small_abs h l hb e, hb, le_abs_self a]

theorem low_ge (l : Low p a) (ha : 0 ≤ a) (e : a ≤ b) : Low p b :=
  l.of_abs_le ((abs_of_nonneg ha).le.trans (e.trans (le_abs_self _)))

theorem low_big (l : Low p a) (ha : 0 ≤ a) (e : a ≤ 1e100 * b) : Low p b := by
  have x := l.div big (by karith)
  rw [sub_zero] at x
  exact low_ge x (by karith [ha]) (by karith [e])

theorem price_small (h : Price p b) (ha : 0 ≤ a) (e : a ≤ 1e100 * b) : Price p a := by
  have x := big.mul h
  rw [zero_add] at x
  exact x.of_le ha e

theorem price_min {a' b' : K} (h : Price p (a-b)) (h' : Price p (a'-b')) :
    Price p (min a a' - min b b') := by
  rcases le_max_iff.mp (abs_min_sub_min_le_max a a' b b') with s|s
  · exact h.of_abs_le s
  · exact h'.of_abs_le s

theorem margin_price {v w : View} (eq : v.leg = w.leg) (h : Price p (v.q - w.q))
    (c : Ann K) : Price p (v.margin c - w.margin c) := by
  rw [View.margin, View.margin, eq]
  apply price_min
  · rw [sub_sub_sub_cancel_right]; exact h.apply 3
  · rw [sub_sub_sub_cancel_left]; exact h.sub_symm.apply 3

end

variable [Request] [Design] [Forecast] [Block]
variable [Zoom]

abbrev width (y : Brochure) := y.slip.year.B0
abbrev room (y : Brochure) := y.slip.dialPrices.Δ

/-- A common width for the nomination. -/
abbrev berthFee (y : Brochure) := width y / 1e30

section
omit [Block]

/-- Scale ordering for the handle prices (angular room, annual
frequency, smoothing). -/
theorem handles (y : Brochure) :
    0 < room y ∧ 1e30 * room y ≤ y.slip.x ∧ 1e50 * y.slip.x ≤ width y := by
  refine ⟨y.slip.room_pos, ?_, ?_⟩
  · rw [room, y.slip.prices_room]
    eprice [y.slip.pos]
  · change _ ≤ y.slip.x * c 100
    eprice [y.slip.pos]

end

/-! ## Input for one year -/

variable [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]
variable [Desk] [Calendar] [RoundTheory]

variable {y : Brochure}
local notation "H" => y.hall
local notation "B" => y.hall.ann
local notation "W" => y.slip.dial
local notation "δ" => room y
local notation "ω" => width y

variable (y) in
/-- Conditions used for planning through the arcs. -/
structure Berth : Prop where
  hub : Hub H
  bay (v) : Bay H (berthFee y) (y.nom v)
  kin : (B).Kinematics (H).d
  studio : Studio H Calendar.dw Cinema.camera
  op (m) : Operates H Calendar.dw m (Table.of H m)
  reel (v) : Reel H Calendar.dw (berthFee y) (y.nom v)
  replay (v v') : Replay H (y.nom v) (y.nom v')
  wholesome (v x) : Wholesome 1e-7 (y.nom v x)
  joint : UniformZ (berthFee y) (Function.uncurry y.nom)
  period {s t} : Round y.slip.time.inherited y.slip.time.slow s t →
    ∀ v x, y.nom (v+s) (AxK.shiftT t x) = y.nom v x
  fwd : Lifts (fun z : Site => (viewer H (y.nom z.1)).map z.2)
  lifts_rev : Lifts (fun z : Site => reverseMap H (y.nom z.1) z.2)
  edges (k) : Lifts ((Cinema.camera.sensor H).edge k)
  price : Calendar.dw * s 650 ≤ 1e-20 * δ
  X : y.slip.X = mon (-y.slip.x)
  eta : (H).d ≤ (H).eta
  floe : Floe H y.nom

namespace Berth

section
variable [Aperture] [Vista] [T.Bridge.Outlook] [Bell] [Rider]
variable [PiecerAll] [Show] [Cellar]
variable [Margin] [Province.Trust] [Forecast.Ready] [KinematicsTheory]
variable [AlmanacTables]

theorem current {p : Province} (hp : p.OK) {w} (hy : Event p 0 y w)
    (hw : ∀ v x, Wholesome 1e-7 (y.nom v x))
    (hr : ∀ {s t}, Round y.slip.time.inherited y.slip.time.slow s t →
      ∀ v x, y.nom (v+s) (AxK.shiftT t x) = y.nom v x)
    (hl : Floe H y.nom) :
    Berth y := by
  have := hp.compact
  have price : Calendar.dw * s 650 ≤ 1e-20 * δ := by
    have gt := Calendar.annulusFee_gt Calendar.today
    rw [ite_eq_left hp.main, ← hy.edition.slip] at gt
    have seq : y.slip.Sequence := by
      rw [hy.edition.slip]
      have h := Calendar.cut Calendar.today
      exact ⟨h.page, h.old_pos, h.rate⟩
    have g := le_trans (mul_le_mul_of_nonneg_right Slip.dialMargin_large y.slip.chi_pos.le)
      y.slip.chi_room.le
    have a := (le_mul_of_one_le_left y.slip.annulusFee_pos.le Slip.dialMargin_one).trans
      seq.cost_chi.le
    apply le_trans (b := Calendar.dw * s 790)
    · exact mul_le_mul_of_nonneg_left (by eprice []) Calendar.dw_nonneg
    · unfold room
      karith [gt, a, g, y.slip.chi_pos]
  have fare : 100 * Fly.fare Calendar.dw ≤ berthFee y := by
    have h : Fly.fare Calendar.dw ≤ _ :=
      le_trans (mul_le_mul_of_nonneg_left (by eprice []) Calendar.dw_nonneg) price
    unfold berthFee
    karith [handles y, h]
  have up : w ≤ berthFee y := by
    refine hy.width.trans ?_
    change _ ≤ y.slip.x * c 100 / _
    eprice [y.slip.pos]
  have screen := Cellar.screens hp
  have palace : Palace H Calendar.dw := hy.hall.symm ▸ screen.palace
  have film := screen.film (s := ⟨0, y, w⟩) hy
  have reel v : Reel H Calendar.dw (berthFee y) (y.nom v) := film.reel v fare up
  have stu := Cinema.plays palace.camera
  have depot := hp.depot
  refine ⟨hy.hall.symm ▸ Hub.of_depot depot, ?_, ?_, stu,
    FlightTheory.operates palace.flight, reel,
    fun _ _ => palace.replay (reel _) (reel _), hw,
    ⟨hy.taut.width.lifts, fun x => (hy.taut.width.hol x).mono (disc_anti up)⟩,
    hr, film.fwd, film.lifts, ?_, price, ?_,
    hy.hall.symm ▸ hp.conditions.d_le_eta, hl⟩
  · intro v
    rw [hy.hall]
    exact Bay.of_depot depot hy.taut (hy.hall ▸ (reel v).toAir) fare
  · rw [hy.hall, depot.d_eq, ← season.one]
    obtain ⟨_, e⟩ := depot.echo
    apply KinematicsTheory.kinematics e depot.mag
    change season.pow 1 ≤ _
    rw [season.one, ← depot.d_eq]
    exact depot.d_small.trans (by karith)
  · intro k
    exact (stu.sensor_link (r := y.print.hall) hy.edition.link.d hy.edition.link.ann k).lifts
  · rw [hy.edition.slip]; rfl

end

/-! ## Prices from the stationary scales -/

variable (g : Berth y)
include g

theorem tiny : Low (1e-20 * δ) ((H).d ^ s 650) := by
  rw [g.hub.d_eq, ← season.nat]
  exact (Calendar.read_power _).2.exactPrice.low.mono g.price

theorem d_pos : 0 < (H).d := g.hub.d_pos
theorem small : (H).d ≤ 1e-100 := g.hub.small

theorem low {x : K} (e : (H).d ^ s 650 ≤ x) : Low (1e-20 * δ) x :=
  low_ge g.tiny (pow_nonneg g.d_pos.le _) e

theorem stride_low : Low (1e-20 * δ) (stride H) :=
  g.low ((show (H).d ^ s 650 ≤ (H).d ^ s 600 by kgrow [g.d_pos, g.small]).trans g.hub.stride_lo)

theorem stride_price : Price 0 (stride H) :=
  Price.one.of_le g.hub.stride_pos.le g.hub.stride_hi

theorem gap_pos : 0 < gap H := pow_pos g.d_pos _
theorem tip_pos : 0 < tip H := pow_pos g.d_pos _
theorem tip_small : tip H ≤ 1 := pow_le_one₀ g.d_pos.le (g.small.trans (by karith))

theorem gap_wide : 1e4 * (W).Δ ≤ gap H := by
  have k : (H).d ^ s 650 ≤ gap H := by unfold gap; kgrow [g.d_pos, g.small]
  karith [small_abs y.slip.dial_Δ.price (g.low k) g.gap_pos.le (by karith [handles y]),
    g.gap_pos, le_abs_self (W).Δ]

theorem a_pos : 0 < (B).a := g.hub.reg.a.pos

theorem a_price : Price 0 (B).a :=
  Price.one.of_le g.a_pos.le g.hub.reg.a_le

theorem a_low : Low (1e-20 * δ) (B).a := by
  have r := g.hub.reg
  have l : (B).quiet ≤ 1 := by karith [r.wide_small, r.near_small, r.quiet_small]
  apply g.low
  apply le_trans _ (g.hub.quiet.trans (mul_le_of_le_one_right g.a_pos.le l))
  kgrow [g.d_pos, g.small]

theorem span {u : View} (hu : u.Good H) : u.Span H :=
  ⟨hu.1, by karith [hu.2, g.gap_pos]⟩

theorem near {x} (hx : |x| ≤ 2 * tip H) : (B).Near ((B).atDepth x) := by
  refine g.hub.reg.quiet_near (D.Door.quiet g.hub.reg ?_)
  rw [(B).x_atDepth g.a_pos.ne']
  refine hx.trans (le_trans ?_ (div_le_div_of_nonneg_right g.hub.quiet (by karith)))
  unfold tip
  kgrow [g.d_pos, g.small]

theorem band {u : View} (hu : u.Good H) : u.q ∈ (B).pocketBand :=
  g.hub.reg.near_wide (g.near hu.1)

theorem angle_good {u : View} (x : |u.x| ≤ 2 * tip H)
    (m : gap H - 1000 * (W).Δ ≤ u.margin B) : u.Good H :=
  ⟨x, by karith [m, g.gap_pos, g.gap_wide]⟩

/-! ## Nomination and positions -/

theorem nom_price (v x) : Price 0 (y.nom v x) := by
  apply price_matrix_iff.mpr
  intro i j
  apply big.of_abs_le
  exact (g.wholesome v x).size i j |>.trans (by karith [le_abs_self (1e100 : K)])

theorem inv_price (v x) : Price 0 (y.nom v x)⁻¹ :=
  price_matrix_iff.mpr fun i j => big.of_abs_le <|
    ((g.wholesome v x).inv_size _ _).trans (by karith [le_abs_self (1e100 : K)])

theorem fair (x) : FairZ (berthFee y) x (Function.uncurry y.nom) :=
  ⟨(g.bay 0).w_pos, g.joint.hol _, fun _ _ => (g.nom_price _ _).mono
    (neg_nonpos.mpr (g.bay 0).w_pos)⟩

theorem here (v x) : Here (y.nom v) x :=
  ⟨g.wholesome v, ⟨_, (g.reel v).width.hol x⟩⟩

theorem circuit (m e) : Circuit H m (Table.of H m) e Calendar.dw :=
  g.studio.circuit (g.reel 0) m e

theorem projects (v) :
    Projects H (y.nom v) (Cinema.camera.move H (y.nom v)) :=
  g.studio.projects (g.reel v)

end Berth

variable (y)
abbrev see (v : K) := observed H (y.nom v)
abbrev rev (v : K) := reverseMap H (y.nom v)

variable {y}

namespace Berth

variable (g : Berth y)
include g

theorem see_eq {v : K} {u : View} {x : K4} :
    see y v u = x ↔ u.cart B = rev y v x :=
  ⟨by rintro rfl; exact ((g.projects v).left _).symm,
    fun e => (g.projects v).right.injective (((g.projects v).left _).trans e)⟩

theorem rev_see (v u) : rev y v (see y v u) = u.cart B :=
  (g.projects v).left _

/-! ## Depth -/

omit g [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] [Desk] [Calendar] [RoundTheory] in
theorem depth_iff {x t : K} :
    t ≤ depth H W x ↔ (1 + t/1000) * (W).a ≤ x ∧ x ≤ tip H - (50+t) * (W).Δ := by
  rw [depth, le_min_iff, ← le_div_iff₀ y.slip.dial_a_pos,
    le_sub_comm (a := x), ← le_div_iff₀ y.slip.dial_Δ_pos]
  exact and_congr (by constructor <;> intro h <;> karith [h]) (by constructor <;> intro h <;> karith [h])

structure Deep (x : K) : Prop where
  lo : 0.994 * (W).a ≤ x
  hi : x ≤ tip H
  pos : 0 < x
  abs : |x| ≤ 2 * tip H
  price : Price 0 x
  low : Low (y.slip.x * 10) x

theorem deep {x} (h : -6 ≤ depth H W x) : Deep (y := y) x := by
  obtain ⟨l, r⟩ := depth_iff.mp h
  have hp := y.slip.dial_a_pos
  have hx : 0 < x := by karith [hp, l]
  have hx' : x ≤ tip H := by karith [r, y.slip.dial_Δ_pos]
  refine ⟨by karith [l], hx', hx, ?_, Price.one.of_le hx.le (hx'.trans g.tip_small),
    low_big y.slip.dial_a.low hp.le (by karith [l, hp])⟩
  rw [abs_of_pos hx]
  karith [hx, hx']

theorem exact {x} (h : -6 ≤ depth H W x) :
    ∃ p, ExactPrice p x ∧ 0 ≤ p ∧ p ≤ y.slip.x * 10 := by
  have d := g.deep h
  obtain ⟨p, k⟩ := between d.price d.low
  exact ⟨p, k, d.price.le k.low, k.price.le d.low⟩

theorem depth_near {x z} (h : -5.6 ≤ depth H W x)
    {p q : ℝ} (hl : Low p x) (e : Price q (z-x)) (hq : p < q) (hδ : δ < q) :
    -6 ≤ depth H W z := by
  have xp := (g.deep (le_trans (by karith) h)).pos
  obtain ⟨l, r⟩ := depth_iff.mp h
  apply depth_iff.mpr
  constructor
  · karith [abs_le.mp (small_abs e hl xp.le hq), xp, l]
  · karith [abs_le.mp (small_abs e y.slip.dial_Δ.low y.slip.dial_Δ_pos.le hδ),
      y.slip.dial_Δ_pos, r]

theorem level {u} (hu : View.Good H u) : (H).level (u.cart B) = u.x :=
  g.studio.rules.level (g.span hu)

theorem level_seen {u} (hu : Moor H W u) (v) :
    |(H).level (see y v u) - u.x| ≤ 1e-20 * u.x := by
  have l := (g.projects v).level (u.cart B)
  have p := (g.deep hu.depth).pos
  rw [g.level hu.good, abs_of_pos p] at l
  exact l.trans (mul_le_mul_of_nonneg_right (by kgrow [g.d_pos, g.small]) p.le)

theorem smooth [ArcTheory] [GenericTheory] {u} (hu : Moor H W u) (v) :
    Smooth (y.nom v) (stride H) (K.real (Cap.C+1)) (see y v u) := by
  have level := abs_le.mp (g.level_seen hu v)
  have d := g.deep hu.depth
  rw [map_add, map_one]
  exact ⟨g.here .., g.hub.soft (g.bay v).air (abs_le.mpr
    ⟨by karith [level, d.pos, d.hi], by karith [level, d.pos, d.hi]⟩)⟩

theorem X_pos : 0 < y.slip.X := by rw [g.X]; exact mon_pos _

theorem front : Hall.front y.slip.X 0.03 ≤ 0.99 * (W).a := by
  have c : Price (y.slip.x * c 63 * 2) (Hall.collar y.slip.X) := by
    rw [Hall.collar, g.X]
    apply (((ExactPrice.mon _).pow _).inv.pow _).price.mono
    rw [Nat.cast_ofNat]
    karith
  have h := small_abs c y.slip.dial_a.low y.slip.dial_a_pos.le
    (by rw [y.slip.prices_a]; eprice [y.slip.pos])
  unfold Hall.front
  karith [abs_le.mp h, y.slip.dial_a_pos]

theorem cone : (H).d ≤ (H).coneWidth y.slip.X 0.03 :=
  g.eta.trans (le_add_of_nonneg_right (div_nonneg (by karith) g.X_pos.le))

end Berth

/-! ## Nearby mooring -/

variable (y) in
/-- Region for direct observation of the nominal arcs (including terminal
portions, before widening for flight certification). -/
structure Canopy (u : View) : Prop where
  depth : -5.6 ≤ Fly.depth H W u.x
  margin : gap H - 104 * (W).Δ ≤ u.margin B

namespace Berth

variable (g : Berth y)
include g
variable {u : View}

theorem moor (hu : Canopy y u) : Moor H W u := by
  have d := le_trans (by karith : (-6:K) ≤ -5.6) hu.depth
  exact ⟨g.angle_good (g.deep d).abs (by karith [hu.margin, y.slip.dial_Δ_pos]),
    d, by karith [hu.margin, y.slip.dial_Δ_pos]⟩

theorem good (hu : Canopy y u) : u.Good H := (g.moor hu).good

theorem nearby [GenericTheory] (hu : Canopy y u)
    {p q : ℝ} (low : Low p u.x) (hq : p + 1.5 * δ ≤ q)
    {v v' x} (hv : Price q (v' - v)) (hx : Price q (x - see y v u)) :
    ∃ w : View, w.leg = u.leg ∧ see y v' w = x ∧
      Price (q - 0.01 * δ) (w.q-u.q) ∧ Moor H W w ∧
      (u.margin B ≤ gap H - 100 * (W).Δ → Pay H W w) := by
  have p0 := (g.deep (g.moor hu).depth).price.le low
  have dx := Cart.price_size.mpr hx
  obtain ⟨w, leg, seen, near⟩ := g.floe.lift v v' u x (g.good hu).1
    (small_le dx (g.low (by kgrow [g.d_pos, g.small])) (pow_nonneg g.d_pos.le _)
      (by karith [handles y, p0, hq]))
  have eq : Price (q - 0.01 * δ) (w.q-u.q) := by
    have dd : Price 0 ((H).d ^ s 647) := Price.one.of_le (pow_nonneg g.d_pos.le _)
      (pow_le_one₀ g.d_pos.le (g.small.trans (by karith)))
    refine Cart.price_size.mp (Price.of_le ?_ (Cart.size_nonneg _) near)
    exact ((dx.div (g.low (by kgrow [g.d_pos, g.small]))).mono (by karith [handles y])).add
      ((dd.mul (hv.abs.of_le (le_min zero_le_one (abs_nonneg _)) (min_le_right ..))).mono
        (by karith [handles y]))
  have δq : δ < q - 0.01 * δ := by karith [handles y, p0, hq]
  have depth : -6 ≤ depth H W w.x :=
    g.depth_near hu.depth low (eq.apply 2) (by karith [handles y, hq]) δq
  have angle := abs_le.mp (small_abs (margin_price leg eq B) y.slip.dial_Δ.low
    y.slip.dial_Δ_pos.le δq)
  have m : Moor H W w :=
    ⟨g.angle_good (g.deep depth).abs (by karith [angle, hu.margin, y.slip.dial_Δ_pos]),
      depth, by karith [angle, hu.margin, y.slip.dial_Δ_pos]⟩
  exact ⟨w, leg, seen, eq, m, fun l => ⟨m, by karith [angle, l, y.slip.dial_Δ_pos]⟩⟩

end Berth

/-! ## Marking the region of likely exemption

We combine sensor edges (using positive parts). In the region
for reading this also gives a way to read arbitrary values of
the leg. We work with the leg read off the sensors without
having to lift a discrete selector.
-/

def legs : Finset Leg := {.right, .left, .north, .south}

variable (y)

def edgeWeight (f : Leg → K) (z : Site) :=
  ∑ k ∈ legs, max 0 ((Cinema.camera.sensor H).edge k (rev y z.1 z.2)) * f k

def edge := edgeWeight y 1

def legValue (f : Leg → K) (z : Site) := edgeWeight y f z / edge y z

def floorX (z : Site) := (H).level (rev y z.1 z.2)

def indication (l e : K) :=
  10 * (min (depth H W l) ((e - gap H) / (W).Δ + 6) + 5)

def mark (z : Site) := indication y (floorX y z) (edge y z)

def berthZone : Set Site := {z | -6 ≤ mark y z}

/-- Room to set out. -/
structure Porch (u : View) : Prop where
  depth : -5.6 ≤ Fly.depth H W u.x
  margin : gap H - 11.6 * (W).Δ ≤ u.margin B

variable {y}
variable {v : K} {u : View}

section
omit [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema] [Desk] [Calendar] [RoundTheory]

theorem Porch.canopy (hu : Porch y u) : Canopy y u :=
  ⟨hu.depth, by karith [hu.margin, y.slip.dial_Δ_pos]⟩

theorem indication_iff {l e} :
    -6 ≤ indication y l e ↔ -5.6 ≤ depth H W l ∧ gap H - 11.6 * (W).Δ ≤ e := by
  have k : (-11.6 : K) ≤ (e - gap H) / (W).Δ ↔ gap H - 11.6 * (W).Δ ≤ e := by
    rw [le_div_iff₀ y.slip.dial_Δ_pos]
    constructor <;> intro h <;> karith [h]
  have m (a : K) : -6 ≤ 10 * (a + 5) ↔ -5.6 ≤ a := by
    constructor <;> intro h <;> karith [h]
  rw [indication, m, le_min_iff, ← k]
  exact and_congr Iff.rfl (by constructor <;> intro h <;> karith [h])

theorem envelope_porch {crop} (hu : Viewer.Envelope H W crop u) : Porch y u :=
  ⟨by karith [hu.depth], by karith [hu.margin, y.slip.dial_Δ_pos]⟩

end

namespace Berth

variable (g : Berth y)
include g

theorem floor_see (hu : u.Good H) (v) :
    floorX y (v, see y v u) = u.x := by
  rw [floorX, g.rev_see, g.level hu]

theorem weight_see (hu : u.Span H) (v f) :
    edgeWeight y f (v, see y v u) = u.margin B * f u.leg := by
  have mem : ∀ k, k ∈ legs := by intro k; cases k <;> decide
  rw [edgeWeight, g.rev_see, Finset.sum_eq_single_of_mem u.leg (mem _)]
  · rw [g.studio.sensor.reads hu, max_eq_right hu.2.le]
  · intro k _ ne
    rw [max_eq_left, zero_mul]
    by_contra! pos
    obtain ⟨w, hw, rfl, e⟩ := g.studio.sensor.finds
      (by rw [g.studio.rules.level hu]; exact hu.1) pos
    exact ne (g.studio.rules.uniq hw hu e).1

theorem edge_see (hu : u.Span H) (v) :
    edge y (v, see y v u) = u.margin B := by
  rw [edge, g.weight_see hu, Pi.one_apply, mul_one]

theorem leg_see (hu : u.Good H) (v f) :
    legValue y f (v, see y v u) = f u.leg := by
  have h := g.span hu
  rw [legValue, g.weight_see h, g.edge_see h, mul_div_cancel_left₀ _ h.2.ne']

theorem mark_see (hu : u.Good H) (v) :
    mark y (v, see y v u) = indication y u.x (u.margin B) := by
  rw [mark, g.floor_see hu, g.edge_see (g.span hu)]

theorem berthZone_see (hu : Porch y u) (v) : (v, see y v u) ∈ berthZone y := by
  show _ ≤ mark ..
  rw [g.mark_see (g.good hu.canopy)]
  exact indication_iff.mpr ⟨hu.depth, hu.margin⟩

theorem edge_pos {z} (hz : z ∈ berthZone y) : 0 < edge y z :=
  lt_of_lt_of_le (by karith [g.gap_pos, g.gap_wide]) (indication_iff.mp hz).2

theorem locate {x} (hz : (v, x) ∈ berthZone y) : ∃ u : View, Porch y u ∧ see y v u = x := by
  have p := g.edge_pos hz
  rw [edge, edgeWeight] at p
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero p.ne'
  have hp : 0 < (Cinema.camera.sensor H).edge k (rev y v x) := by
    by_contra! l
    rw [max_eq_left l, zero_mul] at hk
    contradiction
  obtain ⟨d, m⟩ := indication_iff.mp hz
  have deep := g.deep (le_trans (by karith) d)
  obtain ⟨u, hu, -, e⟩ := g.studio.sensor.finds deep.abs hp
  have e' : see y v u = x := g.see_eq.mpr e
  rw [floorX, ← e, g.studio.rules.level hu] at d
  rw [← e', g.edge_see hu] at m
  exact ⟨u, ⟨d, m⟩, e'⟩

theorem envelope_mark {crop} (hu : Viewer.Envelope H W crop u) (v) :
    4 ≤ mark y (v, see y v u) := by
  have e : -9 ≤ (u.margin B - gap H) / (W).Δ :=
    (le_div_iff₀ y.slip.dial_Δ_pos).mpr (by karith [hu.margin])
  rw [g.mark_see hu.good, indication]
  rcases min_choice (depth H W u.x) ((u.margin B - gap H) / (W).Δ + 6) with h|h <;> karith [h, e, hu.depth]

theorem floor_lifts : Lifts (floorX y) :=
  g.kin.level_lifts.comp g.lifts_rev (mapsTo_univ ..)

theorem weight_lifts (f) : Lifts (edgeWeight y f) :=
  LiftsOn.sum fun k _ => ((LiftsOn.const _).max
    ((g.edges k).comp g.lifts_rev (mapsTo_univ ..))).mul (.const _)

theorem leg_lifts (f) : LiftsOn (legValue y f) (berthZone y) :=
  ((g.weight_lifts f).mono (subset_univ _)).div ((g.weight_lifts _).mono (subset_univ _))
    (fun _ hz => (g.edge_pos hz).ne')

theorem mark_lifts : Lifts (mark y) := by
  have d := g.floor_lifts
  have ha : Lifts (fun z => floorX y z / (W).a) :=
    d.div (.const _) (fun _ _ => y.slip.dial_a_pos.ne')
  have hb : Lifts (fun z => (tip H - floorX y z) / (W).Δ) :=
    ((LiftsOn.const _).sub d).div (.const _) (fun _ _ => y.slip.dial_Δ_pos.ne')
  have hc : Lifts (fun z => (edge y z - gap H) / (W).Δ) :=
    ((g.weight_lifts _).sub (.const _)).div (.const _) (fun _ _ => y.slip.dial_Δ_pos.ne')
  exact (LiftsOn.const _).mul (((((LiftsOn.const _).mul (ha.sub (.const _))).min
    (hb.sub (.const _))).min (hc.add (.const _))).add (.const _))

theorem mark_diff {w} (hu : u.Good H) (hw : View.Good H w) (leg : w.leg = u.leg)
    (h : Price (0.99 * ω) (w.q - u.q)) (v v') :
    |mark y (v', see y v' w) - mark y (v, see y v u)| ≤ 1 := by
  have hx : Price (0.99 * ω) (w.x-u.x) := h.apply 2
  suffices p : Price (0.9 * ω) (mark y (v', see y v' w) - mark y (v, see y v u)) from
    small_le p.abs ExactPrice.one.low zero_le_one (by karith [handles y])
  rw [g.mark_see hw, g.mark_see hu, indication, indication,
    ← mul_sub, add_sub_add_right_eq_sub]
  rw [← zero_add (0.9 * ω)]
  apply (Price.ofNat 10).mul
  apply price_min
  · apply price_min
    · rw [← mul_sub, sub_sub_sub_cancel_right, ← sub_div]
      exact ((Price.ofNat 1000).mul (hx.div y.slip.dial_a.low)).mono
        (by rw [y.slip.prices_a]; karith [handles y])
    · rw [sub_sub_sub_cancel_right, ← sub_div, sub_sub_sub_cancel_left]
      exact (hx.sub_symm.div y.slip.dial_Δ.low).mono (by karith [handles y])
  · rw [add_sub_add_right_eq_sub, ← sub_div, sub_sub_sub_cancel_right]
    exact ((margin_price leg h B).div y.slip.dial_Δ.low).mono (by karith [handles y])

theorem partner [GenericTheory] {v' x}
    (hu : Porch y u) (m : 0 ≤ mark y (v, see y v u))
    (e : Price ω ((v', x) - (v, see y v u))) :
    |mark y (v', x) - mark y (v, see y v u)| ≤ 1 ∧
    ∃ w : View, Porch y w ∧ w.leg = u.leg ∧ Price (0.99 * ω) (w.q-u.q) ∧ see y v' w = x := by
  obtain ⟨w, leg, seen, q, moor, -⟩ := g.nearby (v := v) (v' := v') (x := x) hu.canopy
    (g.deep (g.moor hu.canopy).depth).low (by karith [handles y]) e.fst e.snd
  have q' := q.mono (show 0.99 * ω ≤ _ by karith [handles y])
  rw [← seen]
  have md := g.mark_diff (g.good hu.canopy) moor.good leg q' v v'
  refine ⟨md, w, ?_, leg, q', rfl⟩
  rw [g.mark_see moor.good] at md
  obtain ⟨d, a⟩ := indication_iff.mp
    (show -6 ≤ indication y w.x (w.margin B) by karith [abs_le.mp md, m])
  exact ⟨d, a⟩

end Berth

/-! ## Headings along the angles -/

variable (y)

def start (u : View) := u.Y / (B).a - u.leg.hinge

def reach (k : Leg) (n : K) :=
  k.hi B - (gap H - n * (W).Δ) / (B).a - k.hinge

def along (u : View) (r : K) :=
  u.bend B ((B).a * (u.leg.hinge + r))

abbrev enter (m : Model) (e : Bool) :=
  (Table.of H m).entry H m e

abbrev course (v : K) (m : Model) (e : Bool) :=
  (Table.of H m).unit H e (y.nom v)

abbrev path (v : K) (m : Model) (e : Bool) (u : View) :=
  legRun H (Table.of H m) e (y.nom v) (enter y m e u).1

/-- At the view. -/
abbrev pose (v : K) (m : Model) (e : Bool) (u : View) :=
  (course y v m e).ride (enter y m e u)

variable {y}
variable {m : Model} {e : Bool}

section
omit [Desk] [Calendar] [RoundTheory] [Cinema]

theorem enter_snd (leg : u.leg = m.leg e) :
    (enter y m e u).2 = Wing.sign e * start y u := by
  rw [start, leg]; rfl

theorem path_start (leg : u.leg = m.leg e) (v) :
    path y v m e u (start y u) = pose y v m e u := by
  rw [path, legRun, ← enter_snd leg]

end

namespace Berth

variable (g : Berth y)
include g

theorem hinge (k : Leg) : k.hinge - k.lo B ≤ 2 ∧ k.hi B - k.hinge ≤ 2 := by
  have b := g.hub.reg
  have hπ : K.pi ≤ 4 := by
    simpa only [K.pi, map_ofNat] using K.real_strictMono.monotone Real.pi_le_four
  cases k <;> simp only [Leg.hinge, Leg.lo, Leg.hi] <;> constructor <;>
    karith [hπ, b.offR, b.offL, b.door.pos]

theorem start_lt (hu : u.Good H) : |start y u| < 2 := by
  obtain ⟨l, r⟩ := le_min_iff.mp hu.2
  have lo : u.leg.lo B < u.Y / (B).a := (lt_div_iff₀ g.a_pos).mpr (by karith [l, g.gap_pos])
  have hi : u.Y / (B).a < u.leg.hi B := (div_lt_iff₀ g.a_pos).mpr (by karith [r, g.gap_pos])
  rw [start, abs_lt]
  constructor <;> karith [lo, hi, g.hinge u.leg]

theorem reach_eq (k : Leg) (n) :
    (B).a * k.hi B - (B).a * (k.hinge + reach y k n) = gap H - n * (W).Δ := by
  unfold reach
  karith [div_mul_cancel₀ (gap H - n * (W).Δ) g.a_pos.ne']

theorem start_eq (u : View) : u.Y = (B).a * (u.leg.hinge + start y u) := by
  unfold start
  karith [div_mul_cancel₀ u.Y g.a_pos.ne']

theorem reach_mono (k) : Monotone (reach y k) := by
  intro a b h
  refine le_of_mul_le_mul_left ?_ g.a_pos
  karith [g.reach_eq k a, g.reach_eq k b, h*y.slip.dial_Δ_pos]

theorem reach_low (k) {a b} (h : a+1 ≤ b) :
    Low (ω/4) (reach y k b - reach y k a) := by
  apply Low.mono _ (show δ ≤ ω/4 by karith [handles y])
  apply low_ge y.slip.dial_Δ.low y.slip.dial_Δ_pos.le
  apply le_of_mul_le_mul_left _ g.a_pos
  karith [g.reach_eq k a, g.reach_eq k b, h*y.slip.dial_Δ_pos, g.hub.reg.a_le*y.slip.dial_Δ_pos]

theorem ready_reach (hu : Porch y u) :
    start y u ≤ reach y u.leg 100 := by
  apply le_of_mul_le_mul_left _ g.a_pos
  karith [g.start_eq u, g.reach_eq u.leg 100, (le_min_iff.mp hu.margin).2, y.slip.dial_Δ_pos]

theorem endpoint_ok (hu : Porch y u) :
    reach y u.leg 102 ∈ Icc (start y u) (reach y u.leg 104) :=
  ⟨(g.ready_reach hu).trans (g.reach_mono _ (by karith)), g.reach_mono _ (by karith)⟩

theorem canopy_along (hu : Porch y u)
    {r} (hr : r ∈ Icc (start y u) (reach y u.leg 104)) :
    Canopy y (along y u r) := by
  refine ⟨hu.depth, le_min ?_ ?_⟩
  · change _ ≤ (B).a * (u.leg.hinge + r) - (B).a * u.leg.lo B
    karith [(le_min_iff.mp hu.canopy.margin).1, g.start_eq u, hr.1 * g.a_pos]
  · change _ ≤ (B).a * u.leg.hi B - (B).a * (u.leg.hinge + r)
    karith [g.reach_eq u.leg 104, hr.2 * g.a_pos]

theorem mouth {r} (hr : reach y u.leg 100 ≤ r) :
    (along y u r).margin B ≤ gap H - 100 * (W).Δ := by
  refine (min_le_right ..).trans ?_
  change (B).a * u.leg.hi B - (B).a * (u.leg.hinge + r) ≤ _
  karith [g.reach_eq u.leg 100, hr * g.a_pos]

theorem start_along (u : View) (r) : start y (along y u r) = r := by
  change (B).a * (u.leg.hinge + r) / (B).a - u.leg.hinge = _
  rw [mul_div_cancel_left₀ _ g.a_pos.ne', add_sub_cancel_left]

theorem along_lt {r} (hr : (along y u r).Good H) : |r| < 2 :=
  g.start_along u r ▸ g.start_lt hr

theorem canopy_local (hu : Porch y u)
    {r} (hr : r ∈ disc ω (start y u)) : Canopy y (along y u r) := by
  have p := g.a_price.mul (mem_disc.mp hr).price
  have e := abs_le.mp (small_abs p y.slip.dial_Δ.low y.slip.dial_Δ_pos.le (by karith [handles y]))
  obtain ⟨l, h⟩ := le_min_iff.mp hu.margin
  refine ⟨hu.depth, le_min ?_ ?_⟩
  · change _ ≤ (B).a * (u.leg.hinge + r) - (B).a * u.leg.lo B
    karith [l, g.start_eq u, e]
  · change _ ≤ (B).a * u.leg.hi B - (B).a * (u.leg.hinge + r)
    karith [h, g.start_eq u, e]

/-! ## Shooting along the segment -/

theorem cast_enter (hu : u.Good H) (leg : u.leg = m.leg e) :
    (Table.of H m).view H m e (enter y m e u) = u :=
  (g.circuit m e).cast_entry (g.span hu) leg

theorem base_enter (hu : u.Good H) (leg : u.leg = m.leg e) :
    Base H (enter y m e u).1 := by
  change |((Table.of H m).view H m e (enter y m e u)).x| ≤ _
  rw [g.cast_enter hu leg]
  exact hu.1.trans (by karith [g.tip_pos])

theorem ten_enter (hu : u.Good H) (leg : u.leg = m.leg e) :
    |(enter y m e u).2| ≤ 10 := by
  rw [enter_snd leg, abs_mul, abs_sign, one_mul]
  exact (g.start_lt hu).le.trans (by karith)

theorem pose_see (hu : u.Good H) (leg : u.leg = m.leg e) (v) :
    (pose y v m e u).1 = see y v u := by
  have s := g.studio.shadow (g.reel v) m e (enter y m e u)
  dsimp only at s
  rw [g.cast_enter hu leg] at s
  exact (s hu).symm

theorem cast_along (hu : u.Good H) (leg : u.leg = m.leg e) (r) :
    (Table.of H m).view H m e ((enter y m e u).1, Wing.sign e * r) = along y u r := by
  have yval : ((Table.of H m).view H m e ((enter y m e u).1, Wing.sign e * r)).Y =
      (B).a * (u.leg.hinge + r) := by
    rw [leg]
    change (B).a * (_ + Wing.sign e * (Wing.sign e * r)) = _
    cases e <;> simp [Wing.sign]
  rw [(g.circuit m e).bend (a := enter y m e u) (by rw [g.cast_enter hu leg]; exact g.span hu),
    g.cast_enter hu leg, yval]
  rfl

theorem along_path (hu : u.Good H) (leg : u.leg = m.leg e)
    {r} (hr : (along y u r).Good H) (v) :
    path y v m e u r = pose y v m e (along y u r) := by
  have c := g.cast_along hu leg r
  have i := (g.circuit m e).entry_cast (c.symm ▸ g.span hr)
  rw [c] at i
  rw [pose, enter, i]
  rfl

theorem ready (hu : u.Good H) (leg : u.leg = m.leg e) (v) :
    (course y v m e).Ready (berthFee y) (scale H) (enter y m e u) :=
  (g.bay v).ready (g.op m) e (g.base_enter hu leg) (g.ten_enter hu leg)

section
variable [ShootAPI] [ArcTheory] [GenericTheory] [IntegrationTheory]

theorem aligned (hu : u.Good H) (leg : u.leg = m.leg e) (v) :
    Aligned H e (y.nom v) (pose y v m e u) (Geod.vel (y.nom v) (pose y v m e u)) := by
  let a := enter y m e u
  have k := (g.bay v).bearing (g.op m) e (a := a)
    (g.base_enter hu leg) (g.ten_enter hu leg)
  dsimp only at k
  rw [k.veq] at k
  exact (g.bay v).aligned k

theorem run (hu : Porch y u) (leg : u.leg = m.leg e) (v) :
    Run (y.nom v) (Wing.sign e) (stride H) (100 * Cap.C)
      (path y v m e u) (start y u) (reach y u.leg 104) := by
  have s := g.good hu.canopy
  have a := g.endpoint_ok hu
  have l := a.1.trans a.2
  have b := g.along_lt (g.good (g.canopy_along hu ⟨l, le_rfl⟩))
  exact (g.bay v).run (g.op m) e (g.base_enter s leg)
    (by karith [abs_lt.mp (g.start_lt s)]) (by karith [abs_lt.mp b]) l

end

theorem path_hol [ShootAPI] (hu : u.Good H) (leg : u.leg = m.leg e) (v) :
    Hol (path y v m e u) (disc ω (start y u)) := by
  refine (Tack.hol (g.ready hu leg v)).comp
    ((Hol.const _).pair ((Hol.const (Wing.sign e)).mul Hol.id)) ?_
  intro r hr
  have sg : Price 0 (Wing.sign e : K) := Price.one.of_abs_le (by rw [abs_sign, abs_one])
  apply mem_disc.mpr
  apply high_prod_iff.mpr
  constructor
  · simp
  · change High _ (Wing.sign e * r - _)
    rw [enter_snd leg, ← mul_sub]
    exact (sg.mul_high (mem_disc.mp hr)).mono
      (by unfold Geod.fee berthFee; karith [handles y])

/-- Stability of both the initial phase and phase at goal. -/
theorem compare [ShootAPI] [ArcTheory] [GenericTheory]
    {t : View} {v'} (hu : Porch y u) (ht : Porch y t)
    (same : t.leg = u.leg) (leg : u.leg = m.leg e)
    (ht' : Price (0.99 * ω) (t.q - u.q)) (hv : Price ω (v'-v)) :
    Price (0.9 * ω) (pose y v' m e t - pose y v m e u) ∧
    Price (0.9 * ω) (path y v' m e t (reach y t.leg 102) -
      path y v m e u (reach y u.leg 102)) := by
  have hu' := g.good hu.canopy
  have l : Low (1e-20 * δ) ((H).d ^ s 616) := g.low (by kgrow [g.d_pos, g.small])
  have p : Price (0.95 * ω) (enter y m e t - enter y m e u) := by
    apply Cart.price_size.mp
    refine Price.of_le ?_ (Cart.size_nonneg _) <|
      (g.circuit m e).lip (g.span (g.good ht.canopy)) (g.span hu') (same.trans leg) leg
    exact (l.inv.mul (Cart.price_size.mpr ht')).mono (by karith [handles y])
  have get {a a' : Coord K}
      (ha : (course y v m e).Ready (berthFee y) (scale H) a)
      (hp : Price (0.95 * ω) (a'-a)) :
      Price (0.9 * ω) ((course y v' m e).ride a' - (course y v m e).ride a) :=
    (Tack.compare ha g.joint.lifts g.fair
      (by unfold Geod.fee berthFee; karith [handles y]) (hv.mono (by karith [handles y])) hp).mono
      (by unfold Geod.fee berthFee; karith [handles y])
  rw [same]
  refine ⟨get (g.ready hu' leg _) p, get ?_ (price_prod_iff.mpr ⟨p.fst, by simp⟩)⟩
  apply (g.bay v).ready (g.op m) e
  · exact g.base_enter hu' leg
  change |Wing.sign e * reach y u.leg 102| ≤ 10
  rw [abs_mul, abs_sign, one_mul]
  exact (g.along_lt (g.good (g.canopy_along hu (g.endpoint_ok hu)))).le.trans (by karith)

end Berth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor
