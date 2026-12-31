module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetAlchemy
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.Currency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Contacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty.Path
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTruck
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Springs.Sea
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.FacetZinc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Compass
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Kettle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.DGeoMeasure
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWidths

/-!
# Soundings along the wall

Here we set up the numerical scales and ruling motions for the wall
spring arguments. Some first applications are at the end: covering
actual motions by the contact tests, and using properties of the
resulting walks, in particular to show that we have matching of the
wall charts under Silvering.

* Hoard, Reserve and Fresh: scales for one year.
* Airflow: prepare walks in angular time. Also axial variation.
* Post, Locker: a chart position, a working year.
* Rigging the walks: journey criterion, marching, tails back to launch.
* Fleet: coupon setting for walks; applying the Register.
* Canvas: access to scores on a chart.
* Light layout and blur.
* Matching on a mask.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Springs

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Kettle KSolve KArith

section

open ZoomCalc Silo Zinc Calendar

/-! ## The fixed aperture and parallels -/

section
open scoped D.Geo.Shore

variable [Zoom] [Grain]

theorem tiny : Tiny p ep where
  pos := by kshore [Grain.pos]
  size := by
    have : Grain.p ≤ 1e-40 := Grain.tiny.trans (by norm_num)
    kshore [this]
  formula := by
    unfold ep p Grain.ep
    rw [map_mul, K.sqrt_real]

theorem p_stamp : Stamp 0 p :=
  .of_exact (.real Grain.pos.ne') tiny.pos

open AxK

variable {x : KV 4}

theorem u_eq (hr : 0 < srad x) : u x * p = Room.Polaris.u x := by
  have q := parallel_u hr
  have eqn : 1 - (Room.Zones.ray x 3)^2 = Room.Polaris.u x ^ 2 := by
    have i := q.eqn
    rw [ax, sq_abs] at i
    exact sub_eq_of_eq_add' i.symm
  rw [u, div_mul_cancel₀ _ tiny.pos.ne', eqn, K.sqrt_sq q.radius]

theorem parallel (hr : 0 < srad x) : Parallel (ax x) (u x * p) :=
  (u_eq hr).symm ▸ parallel_u hr

end

/-! ## Scales

Here `p` is standard, `d` is very small but needn't be infinitesimal
in a late year, `s` (hall field) is very small on this scale, and
many geometric errors are controlled by powers of `d`.

Particularly fine measurements are needed for a fresh year (age 0).
Then `d` has price exactly 1; it's convenient to do fee comparisons.
-/

section
variable [Request] [Design] [Block]

structure Hoard [Zoom] [Grain] (g : Hall K) : Prop where
  pos : 0 < g.d
  tiny_d : g.d ≤ p
  spin_lo : g.d ^ s 500 ≤ g.s
  spin_hi : g.s ≤ 0.01
  short : g.h ≤ 0.01

variable [Forecast]

section
variable [Zoom]

/-- The width used in wall scores for both kinds of zone. -/
abbrev caliper (b : Brochure) : K := b.slip.width.wide

structure Fresh (b : Brochure) : Prop where
  stamp : Stamp 1 b.hall.d
  width : Stamp (s 274) (caliper b)
  jewel : (s 790 : ℝ) ≤ b.slip.x / b.slip.page.v 244.25

structure Reserve [Grain] (b : Brochure) : Prop extends Hoard b.hall where
  lip : b.slip.dial.a ≤ b.hall.d ^ s 630
  mouth : b.slip.dial.Hdiam ≤ b.hall.d ^ s 630
  fee : b.slip.old * c 75 ≤ b.slip.x * c 100
  cash : 0 ≤ b.slip.x * c 100
  fresh : b.slip.age = 0 → Fresh b

end

section

variable [Zoom]

private theorem lip_room {a : Slip} {w : ℝ} {d : K}
    (t : a.Cut) (g : a.Patterns w) (d0 : Stamp w d) :
    a.dial.a ≤ d ^ s 630 ∧ a.dial.Hdiam ≤ d ^ s 630 := by
  have q : a.Sequence := ⟨t.page, t.old_pos, t.rate⟩
  have step : w * s 630 < a.dialPrices.W := by
    rcases g.d_cases with ⟨rfl, _⟩ | ⟨rfl, same, old⟩
    · rw [zero_mul]; exact q.W_pos
    refine lt_of_lt_of_le ?_ a.pitch_W
    have k := g.x_base
    have i := q.room_pitch
    rw [same] at k
    rw [a.prices_room, old] at i
    eprice [k, i]
  constructor
  · refine (Tag.lt (Tag.of_exact a.dial_a a.dial_a_pos) (d0.pow _) ?_).le
    rw [a.prices_a]
    exact step.trans ((q.W_lt_delta.trans q.delta_lt_x).trans_le (by karith [a.pos]))
  · exact (Tag.lt (Tag.of_exact a.H_price a.H_pos) (d0.pow _) step).le

variable [AlmanacTables] [Desk] [Calendar] [Bell]

private theorem fresh_year (l : lane = .main)
    {b : Brochure} {i : ℤ} (book : b.slip = slip i) (hi : Run i)
    (g : b.slip.Patterns dw) (d0 : Stamp dw b.hall.d)
    (age : b.slip.age = 0) :
    Fresh b := by
  have early : dw = 1 := by
    rcases g.d_cases with h|h
    · rw [age] at h; exact (by decide : (0:Fin 32).val ≠ 31) h.2 |>.elim
    · exact h.1
  refine ⟨early ▸ d0, ?_, ?_⟩
  · unfold caliper
    rw [book] at age ⊢
    have y : yr i = 0 := by simp [yr, hi, age]
    have w := stamp_wide_mild l (hi.mono (show i ≤ i+1 from by omega)) (by rw [y]; decide)
    rw [y, Int.cast_zero, add_zero] at w
    exact w
  · have k := g.x_base
    rw [early] at k
    eprice [k]

variable [Grain] [Aperture] [Vista] [Rider] [T.Ridge] [T.Glide.Loop] [T.Glide.Cap]
  [Margin] [T.Bridge.Outlook] [Geod.RoundTheory] [Province.Trust] {p₀ : Province}

private theorem hoard (p_ok : p₀.OK) (grain : p₀.hall.d ≤ p) :
    Hoard p₀.hall := by
  have t := p_ok.depot
  have m := t.mag
  have dial : KSolve.Dial p₀.hall.d season.pow :=
    ⟨m.add, m.pos, m.anti.antitone, season.one.trans t.d_eq.symm,
      t.d_small.trans (by karith)⟩
  refine ⟨t.d_pos, grain, ?_, ?_, ?_⟩
  · rw [t.s_eq]
    ksolve (dial := dial) []
  · rw [t.s_eq]
    ksolve (dial := dial) []
  · rw [t.h_eq]
    ksolve (dial := dial) []

theorem reserve [Forecast.Ready] (p_ok : p₀.OK) {j : Stagebill} (hj : j.OK p₀)
    (grain : j.b.hall.d ≤ p) :
    Reserve j.b := by
  have run : Run j.i := today.mono (by rcases hj.index with e|e <;> omega)
  let := p_ok.compact
  have t : j.b.slip.Cut := hj.edition.slip.symm ▸ Calendar.cut run
  have g : j.b.slip.Patterns dw := hj.edition.slip.symm ▸ patterns p_ok.main run
  have d0 : Stamp dw j.b.hall.d := by
    rw [hj.hall, p_ok.depot.d_eq]; exact stamp_scale
  obtain ⟨l, r⟩ := lip_room t g d0
  refine ⟨?_, l, r, ?_, ?_, fresh_year p_ok.main hj.edition.slip run g d0⟩
  · rw [hj.hall] at grain ⊢
    exact hoard p_ok grain
  · eprice [t.old_mul, t.old_pos]
  · eprice [j.b.slip.pos]

omit [Grain] [T.Ridge] [T.Glide.Loop] [T.Glide.Cap] [Margin]
  [T.Bridge.Outlook] [Geod.RoundTheory] [Province.Trust] in
theorem paired_fee (p_ok : p₀.OK) {e : Ensemble} (he : e.OK p₀) (pair : e.pair) :
    e.z.b.slip.old * c 75 ≤ e.y.b.slip.x * c 100 := by
  let := p_ok.compact
  obtain ⟨y, z, _⟩ := he.pair pair
  rw [he.z.edition.slip, he.y.edition.slip, y, z]
  have old : (slip 1).old = (slip 0).x := (sendsTo today).old
  rw [old]
  eprice [(slip 0).pos]

end

end

/-! ## Spatial variation and radial motion -/

open AxK
variable [Zoom]
variable {g : Hall K} {x y : KV 4}

/-- Small spatial and rescaled radial change; time is free. -/
structure Close (g : Hall K) (δ : K) (x y : KV 4) : Prop where
  size : Cart.size (Hall.spatialPart (y-x)) ≤ δ
  radial : |g.R y - g.R x| ≤ δ

namespace Close

variable [GenericAPI.SizeTheory] {δ : K}

private theorem spatial (x : KV 4) :
    Cart.size (Hall.spatialPart x) ≤ Cart.size x :=
  Compass.size_le (Cart.size_nonneg _) (fun i => Compass.comp x i.succ)

theorem symm (h : Close g δ x y) : Close g δ y x where
  size := by
    rw [← neg_sub]
    change Cart.size (-Hall.spatialPart (y-x)) ≤ _
    rw [Cart.size_neg]
    exact h.size
  radial := by rw [abs_sub_comm]; exact h.radial

theorem shift (x : KV 4) (t : K) (d : 0 ≤ δ) :
    Close g δ x (shiftT t x) := by
  have pos : Hall.spatialPart (shiftT t x) = Hall.spatialPart x :=
    ksp_ktx _ _
  constructor
  · change Cart.size (Hall.spatialPart (shiftT t x) - Hall.spatialPart x) ≤ _
    rwa [pos, sub_self, Cart.size_zero]
  · unfold Hall.R Hall.radius
    rwa [pos, sub_self, abs_zero]

end Close

theorem lat_ray (h : 2 ≤ srad x) :
    Zinc.lat x = Room.Zones.ray x 3 := by
  rw [Zinc.lat, max_eq_right (show 2 ≤ Hall.radius x from h),
    div_eq_inv_mul]
  rfl

theorem lat_sdir (h : 2 ≤ srad x) : Zinc.lat x = sdir x 2 :=
  lat_ray h

theorem u_same [Grain] (h : sdir x 2 = sdir y 2) : u x = u y := by
  change Room.Zones.ray x 3 = Room.Zones.ray y 3 at h
  rw [u, u, h]

variable [Request] [Design] [Block] [Grain]

namespace Hoard

variable (h : Hoard g)
include h

theorem dial : 0 < g.d ∧ g.d ≤ 0.5 :=
  ⟨h.pos, h.tiny_d.trans (tiny.size.trans (by karith))⟩

theorem pow_pos (n : ℕ) : 0 < g.d ^ n :=
  _root_.pow_pos h.pos _

theorem spin_pos : 0 < g.s := (h.pow_pos _).trans_le h.spin_lo

theorem radius_eq (x : KV 4) : srad x = 3 + g.s * g.R x := by
  have m : g.R x * g.s = srad x - 3 := div_mul_cancel₀ _ h.spin_pos.ne'
  rw [mul_comm, m, add_sub_cancel]

/-- The radial trench has healthy radius. -/
theorem trench_radius (m : |g.R x - 0.116| ≤ ep) :
    srad x ∈ Set.Icc 2.99 3.01 := by
  have z := abs_le.mp m
  have lo : 0 ≤ g.R x := by karith [z.1, tiny.e_size, tiny.one]
  have hi : g.R x ≤ 1 := by karith [z.2, tiny.e_size, tiny.one]
  rw [h.radius_eq]
  exact ⟨by karith [h.spin_pos * lo],
    by karith [h.spin_pos * hi, h.spin_hi]⟩

private theorem ray_pt (hx : 0 < srad x) (r : K) (good : 0 < 3 + g.s * r) :
    ∃ y, g.R y = r ∧ sdir y = sdir x ∧ y-x = (g.s * (r-g.R x)) • dr x := by
  let r' := 3 + g.s * r
  let y := ktx (x 0) (r' • sdir x)
  have b : srad y = r' :=
    Compass.srad_ray _ (Compass.unit hx.ne') _ good.le
  refine ⟨y, ?_, ?_, ?_⟩
  · change (srad y - 3) / g.s = r
    rw [b]
    exact (div_eq_iff h.spin_pos.ne').mpr (by dsimp [r']; karith)
  · rw [sdir, b]
    unfold y
    rw [ksp_ktx, inv_smul_smul₀ good.ne']
  · unfold y
    rw [Compass.on_ray hx.ne', add_sub_cancel_left, h.radius_eq,
      show r' - (3 + g.s * g.R x) = g.s * (r-g.R x) by dsimp [r']; karith]

/-- A point on the same ray at the right end of the trench. -/
theorem promontory (hx : 0 < srad x) :
    ∃ y, g.R y = 0.116 + ep ∧ sdir y = sdir x := by
  have r : 0 < 0.116 + ep := by karith [tiny.e_pos]
  obtain ⟨y, f, d, _⟩ := h.ray_pt hx (0.116 + ep) (by karith [h.spin_pos * r])
  exact ⟨y, f, d⟩

theorem stretch [GenericAPI.SizeTheory] (hx : 0 < srad x) {δ : K} (d : 0 ≤ δ) :
    ∃ y, Close g δ x y ∧ g.R y = g.R x + δ ∧ sdir y = sdir x := by
  obtain ⟨y, f, u, e⟩ := h.ray_pt hx (g.R x + δ)
    (by rw [mul_add, ← add_assoc, ← h.radius_eq]
        exact add_pos_of_pos_of_nonneg hx (mul_nonneg h.spin_pos.le d))
  refine ⟨y, ⟨(Close.spatial _).trans ?_, ?_⟩, f, u⟩
  · rw [e, add_sub_cancel_left, Cart.size_smul,
      abs_of_nonneg (mul_nonneg h.spin_pos.le d)]
    exact (mul_le_of_le_one_right (mul_nonneg h.spin_pos.le d) (Compass.dr_size x)).trans
      (mul_le_of_le_one_left d (h.spin_hi.trans (by karith)))
  · rw [f, add_sub_cancel_left, abs_of_nonneg d]

end Hoard

/-! ## Measurements at a fresh year -/

variable [Forecast]

namespace Fresh

section
omit [Grain]

variable {b : Brochure} (f : Fresh b)
include f

theorem rate (n : ℕ) : Stamp n (b.hall.d ^ n) := by
  convert f.stamp.pow n using 1
  rw [one_mul]

theorem bounds {x : K} {n : ℕ} (h : High n x) : |x| ≤ b.hall.d ^ n :=
  (h.abs_lt (f.rate n).low).le.trans_eq (abs_of_pos (f.rate n).pos)

theorem lost : High 0 ((b.hall.d ^ s 287) / caliper b) :=
  ((f.rate (s 287)).div f.width).price.high (by price [])

theorem closer [GenericAPI.SizeTheory]
    (d : High (s 289) (y-x)) (r : High (s 289) (b.hall.R y - b.hall.R x)) :
    Close b.hall (b.hall.d ^ s 288) x y := by
  have fee : (s 288 : ℝ) ≤ s 289 := by price []
  exact ⟨(Close.spatial _).trans ((le_abs_self _).trans
    (f.bounds (Cart.high_size.mpr (d.mono fee)))), f.bounds (r.mono fee)⟩

end

variable {b : Brochure} (f : Fresh b)
include f

theorem harbor_lost : High 0 (mon (s 301) / p / caliper b) :=
  (((Tag.mon (s 301)).div p_stamp).div f.width).price.high (by price [])

theorem close_jewel [GenericAPI.SizeTheory] (h : Hoard b.hall)
    (d : y ∈ disc (b.slip.x / b.slip.page.v 244.25) x) :
    Close b.hall (b.hall.d ^ s 259) x y := by
  have budget : (s 710 : ℝ) ≤ b.slip.x / b.slip.page.v 244.25 :=
    le_trans (by price []) f.jewel
  have tiny : Cart.size (y-x) ≤ b.hall.d ^ s 710 :=
    (le_abs_self _).trans (f.bounds (Cart.high_size.mpr ((mem_disc.mp d).mono budget)))
  refine ⟨(Close.spatial _).trans (tiny.trans ?_), ?_⟩
  · ksolve (dial := h.dial) []
  · rw [Hall.R, Hall.R, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos h.spin_pos]
    refine (div_le_iff₀ h.spin_pos).mpr ((Compass.srad_lip y x).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left h.spin_lo (h.pow_pos _).le)))
    ksolve (dial := h.dial) [tiny]

end Fresh

end

/-! ## Along a ruling -/

section

open ZoomCalc Set

variable [Zoom]

private theorem scalar_lip [IntegrationTheory]
    {f df : K → K} {a b t v L : K} (x : t ∈ Icc a b) (y : v ∈ Icc a b)
    (lift : LiftsOn f (Icc a b))
    (dif : ∀ s ∈ Icc a b, HasDifZ f s 1 (df s))
    (size : ∀ s ∈ Icc a b, |df s| ≤ L) :
    |f v - f t| ≤ L * |v-t| := by
  wlog r : t ≤ v generalizing t v
  · rw [abs_sub_comm, abs_sub_comm v]
    exact this y x (le_of_not_ge r)
  rcases r.eq_or_lt with rfl|lt
  · simp
  have i := Icc_subset_Icc x.1 y.2
  have j := Ioo_subset_Icc_self.trans i
  obtain ⟨z, hz, e⟩ := mean_valueZ lt (lift.mono i) (fun _ h => dif _ (j h))
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_right (size _ (j hz)) (abs_nonneg _)

section

variable [GenericAPI.SizeTheory]

theorem cap_a (z : Param K) : |z.1 1| ≤ Cart.size z :=
  let i : Cart.Index (Param K) := Sum.inl ⟨(1 : Fin 3), ()⟩
  Cart.abs_coord_le_size z i

theorem cap_t (z : Param K) : |z.2| ≤ Cart.size z :=
  let i : Cart.Index (Param K) := Sum.inr ()
  Cart.abs_coord_le_size z i

private theorem cap_ax (q : State K) : |q.2.1 2| ≤ Cart.size q :=
  let i : Cart.Index (State K) := Sum.inr (Sum.inl ⟨(2 : Fin 3), ()⟩)
  Cart.abs_coord_le_size q i

private theorem cap_r (q : State K) : |q.2.2| ≤ Cart.size q :=
  let i : Cart.Index (State K) := Sum.inr (Sum.inr ())
  Cart.abs_coord_le_size q i

private theorem tic : Cart.size ((0, 1) : Param K) ≤ 1 := by
  refine Cart.size_le_iff.mpr ⟨zero_le_one, ?_⟩
  rintro (⟨i, ⟨⟩⟩ | ⟨⟩)
  · exact (abs_zero (α:=K)).trans_le zero_le_one
  · exact abs_one.le

end

section

variable {p err δ : K} {w : Copy} {c : Course K} (r : c.Ready p w err δ)
include r

theorem hol_course {z : Param K} (h : z ∈ band p) : HolAt c z := by
  obtain ⟨t, b⟩ := r.temper
  exact ⟨t, b z h⟩

variable [GenericAPI.SizeTheory]

theorem axial_err {z : Param K} (h : z ∈ band p) :
    |(c z).2.1 2 - (z.1 1).cos * z.2.cos| ≤ err := by
  have f : (orbit p w z).2.1 2 = (z.1 1).cos * z.2.cos := unit_last ..
  rw [← f]
  exact (cap_ax _).trans (r.pos z h)

theorem radial_err {z : Param K} (h : z ∈ band p) :
    |(c z).2.2 - radial p w (z.1 1) z.2| ≤ err :=
  (cap_r _).trans (r.pos z h)

variable [IntegrationTheory] [ArcTheory] [ElemTheory]

/-- Variation of the axial height *error*. -/
theorem axial_sec {l : Vec K} {t v : K} (x : (l, t) ∈ band p) (y : (l, v) ∈ band p) :
    |((c (l, v)).2.1 2 - (l 1).cos * v.cos) - ((c (l, t)).2.1 2 - (l 1).cos * t.cos)| ≤
      err * |v-t| := by
  have all (s : K) (hs : s ∈ Icc (-1.159) 1.159) : (l, s) ∈ band p :=
    ⟨x.1, abs_le.mpr hs⟩
  refine scalar_lip (f := fun s => (c (l, s)).2.1 2 - (l 1).cos * s.cos)
    (df := fun s => (c.speed (l, s)).2.1 2 - (-((l 1).cos * s.sin)))
    (show t ∈ Icc _ _ from abs_le.mp x.2) (abs_le.mp y.2)
    (((r.lifts.comp ((LiftsOn.const l).pair .id) (fun _ h => all _ h)).snd.fst.apply 2).sub
      ((LiftsOn.const _).mul LiftsOn.id.cos)) ?_ ?_
  · intro s hs
    have u := ((HasDifZ.const l).pair (HasDifZ.id (x := s) (v := 1))).comp
      (hol_course r (all s hs))
    apply (u.snd.fst.apply 2).sub
    simpa only [smul_eq_mul, mul_one, mul_neg] using
      (HasDifZ.id (x := s) (v := 1)).cos.const_smul (l 1).cos
  · intro s hs
    have f : (orbitDot p w (l, s)).2.1 2 = -((l 1).cos * s.sin) := unitDot_last ..
    rw [← f]
    have d := r.var (l, s) (0, 1) (all s hs) tic
    rw [orbitVar_time] at d
    exact (cap_ax _).trans d

end

/-- Regular position chart. -/
structure Airflow (p : K) (g : Param K → Pt K) : Prop where
  lift : LiftsOn g (band p)
  hol {z} : z ∈ band p → HolAt g z

namespace Airflow

variable {p : K} {g : Param K → Pt K} (r : Airflow p g)
include r

theorem cruise [ArcTheory] [GenericAPI.SizeTheory] [IntegrationTheory]
    {l : Vec K} {h : K} (short : h ≤ 0.01)
    (safe : ∀ t ∈ Icc (-1.13) 1.13, (l, t) ∈ band p ∧ 1 ≤ |g (l, t) 3| ∧
      Cart.size (difZ g (l, t) (0, 1)) ≤ 10) :
    Jetty.Cruise h (fun t => g (l, t)) (-1.13) 1.13 := by
  have lift := r.lift.comp ((LiftsOn.const l).pair .id) (fun _ ht => (safe _ ht).1)
  have line (a : K) : HasDifZ (fun t => (l, t)) a 1 (0, 1) :=
    (HasDifZ.const l).pair .id
  refine ⟨lift, 10, by karith, by karith, ?_, 0, ?_⟩
  · intro t ht s hs
    exact Compass.size_le (mul_nonneg (by karith) (abs_nonneg _))
      (fun i => scalar_lip hs ht (lift.apply i)
        (fun a ha => ((line a).comp (r.hol (safe a ha).1)).apply i)
        (fun _ h => (Compass.comp _ i).trans (safe _ h).2.2))
  · intro t ht _ _ _ _ hot
    have : 1 ≤ 2 * h.sqrt :=
      (safe _ ht).2.1.trans ((le_add_of_nonneg_left (abs_nonneg _)).trans hot)
    have p : 0 < h := K.sqrt_pos.mp (by karith [this])
    exact False.elim (by karith [this*this, this, K.sq_sqrt p.le, short])

/-- A path given on a neighborhood at each time by an affine
angular march. -/
theorem along [ArcTheory]
    {l : Vec K} {t d : K} {f : K → Pt K} {S : Set K}
    (e : ∀ s ∈ S, f =ᶠ[nhdsZ s] fun u => g (l, t+u*d))
    (wide : ∀ s ∈ S, (l, t+s*d) ∈ band p) :
    LiftsOn f S ∧ ∀ s ∈ S, HolAt f s ∧
      difZ f s 1 = difZ g (l, t+s*d) (0, d) := by
  constructor
  · have a := r.lift.comp
      ((LiftsOn.const l).pair ((LiftsOn.const t).add (LiftsOn.id.mul (.const d))))
      (fun _ h => wide _ h)
    exact a.congr (fun s hs => (of_eventually_nhdsZ (e s hs)).symm)
  intro s hs
  have h := r.hol (wide s hs)
  constructor
  · exact (h.comp (f := fun u => (l, t+u*d)) (x := s) ((HolAt.const l).pair
      ((HolAt.const t).add (HolAt.id.mul (.const d))))).congr (e s hs).symm
  · have a : HasDifZ (fun u => (l, t+u*d)) s 1 (0, d) := by
      apply (HasDifZ.const l).pair
      apply ((HasDifZ.const t).add ((HasDifZ.id (x := s) (v := 1)).mul (.const d))).congr_value
      simp
    exact ((a.comp h).congr (e s hs).symm).difZ

end Airflow

/-! ## Slot hints -/

open Zinc

variable [Request] [Design] [Block] [Grain] {g : Hall K}

namespace Hoard

variable (h : Hoard g)
include h

theorem ground (k : ℕ) (cost : k ≤ s 201 := by price []) :
    g.d ^ s 201 ≤ p ^ k :=
  (pow_le_pow_of_le_one h.pos.le (h.dial.2.trans (by karith)) cost).trans
    (pow_le_pow_left₀ h.pos.le h.tiny_d _)

theorem sand : g.d ^ s 201 ≤ p := by simpa only [pow_one] using h.ground 1

theorem dune : g.d ^ s 201 ≤ ep :=
  (h.ground 2).trans (by karith [tiny.sq_le, tiny.e_pos])

theorem slide_cost (n : ℕ) :
    g.d ^ n / p^10 ≤ g.d ^ n / g.d ^ s 201 :=
  div_le_div_of_nonneg_left (h.pow_pos _).le (h.pow_pos _) (h.ground 10)

/-- Slot bounding many angular and radial errors. -/
abbrev drift (g : Hall K) : K := g.d ^ s 220

theorem drift_small : drift g ≤ 1e-14 * p^2 := by
  ksolve (dial := h.dial) [h.ground 2]

theorem err_step : g.d ^ s 390 ≤ drift g := by
  ksolve (dial := h.dial) []

end Hoard

end

/-! ## Score variation -/

section

open ZoomCalc Set

variable [Zoom] {w x y : K}

theorem tape_close (h : High 0 ((x-y)/w)) :
    High 0 (tape w x - tape w y) :=
  h.of_abs_le <| (abs_min_sub_min_le_max ..).trans <|
    max_le (by rw [sub_self, abs_zero]; apply abs_nonneg) <|
    (abs_max_sub_max_le_max ..).trans <|
    max_le (by rw [sub_self, abs_zero]; apply abs_nonneg)
      (by rw [sub_sub_sub_cancel_right, sub_div])

theorem tape_dif [ArcTheory] {g f : K → K} {s d : K}
    (clip : g =ᶠ[nhdsZ s] fun t => tape w (f t))
    (active : g s ∈ Icc 0 2)
    (hol : HolAt f s) (dif : HasDifZ f s 1 d) :
    HasDifZ g s 1 (d/w) := by
  let raw (t : K) := f t * w⁻¹ - 50
  have r : HolAt raw s := (hol.mul (.const _)).sub (.const _)
  have q : HasDifZ raw s 1 (d/w) :=
    ((dif.mul (.const _)).sub (.const _)).congr_value (by
      simp only [mul_zero, add_zero, sub_zero, div_eq_mul_inv])
  simp only [tape, div_eq_mul_inv] at clip
  rw [of_eventually_nhdsZ clip] at active
  have m : min 30 (max (-70) (raw s)) ∈ Icc 0 2 := active
  have i : raw s ∈ Icc 0 2 := by kettle [m]
  apply q.congr
  filter_upwards [clip, r.contAtZ.tendsto.eventually (disc_mem_nhdsZ 0)] with t ht small
  rw [ht]
  change raw t = min 30 (max (-70) (raw t))
  kettle [i, mem_disc.mp small]

end

section

open ZoomCalc Silo Zinc Roads Set
open Room (Pin)
open DSL (Coord Launch)

variable [Request] [Design] [Forecast] [Block] [Zoom] [Grain] [Factory]

/-! ## Positions and flags -/

/-- Basic properties of a year. -/
structure Locker (b : Brochure) : Prop extends Reserve b, Packed b where
  arm (w e) : Arm Factory.studio b w e
  air (w e v) : Airflow p (Factory.studio.place b w e v)
  thin : width b ≤ b.hall.d ^ s 272 / 1000

/-- A chart position in the sight strip. -/
structure Post (b : Brochure) (w : Copy) (e : Bool) (z : Param K) (x : Pin) : Prop where
  sight : Wall.sight z
  place : Place b w e z x

variable {b : Brochure} {w : Copy} {e : Bool} {z : Param K} {x : Pin} {v : K}

section
omit [Request] [Design] [Forecast] [Block] [Factory]

theorem broad (h : sight z) : z ∈ band p :=
  ⟨⟨by karith [h.1.1, tiny.pos], by karith [h.1.2, tiny.pos]⟩, h.2.trans (by karith)⟩

theorem sheet (h : sight z) : z ∈ Course.sheet p :=
  ⟨⟨by karith [h.1.1, tiny.pos], by karith [h.1.2, tiny.pos]⟩, h.2.trans (by karith)⟩

theorem sight_of (h : 0 ≤ depth w (z.1 1)) (t : |z.2| ≤ 1.15) : sight z :=
  have a := le_min_iff.mp h
  ⟨⟨by karith [a.1, (tiny.low_bd w).1, tiny.pos],
    by karith [a.2, (tiny.high_bd w).2, tiny.pos]⟩, t⟩

end

namespace Post

variable (h : Post b w e z x)
include h

theorem band : z ∈ Wall.band p := broad h.sight
theorem sheet : z ∈ Course.sheet p := Springs.sheet h.sight
theorem time : |z.2| ≤ 1.15 := h.sight.2

theorem site (l : Locker b) : Site b.hall w e z x.2 :=
  l.site h.band h.place

end Post

namespace Locker

variable (l : Locker b)
include l

theorem ok (w e) : (Factory.studio.rig b w e).OK :=
  ((l.arm w e).cinch 0).ok

theorem pos_width : 0 < width b :=
  (l.ok .plus false).w_pos

theorem zone_sight {d : K} (pos : 0 ≤ d)
    (h : Clear w (d*width b) 1.15 z) : sight z :=
  sight_of ((mul_nonneg pos l.pos_width.le).trans h.1) h.2

theorem flying_post (h : flying b w x) :
    ∃ e z, Post b w e z x ∧ 42 * width b ≤ depth w (z.1 1) := by
  obtain ⟨e, z, c, i⟩ := h
  exact ⟨e, z, ⟨l.zone_sight (by karith) c, i⟩, c.1⟩

local notation "r" => Factory.studio.rig b w e
local notation "f" => Factory.studio.half b w e v

omit l in
theorem clear_iff {z : Param K} {d t : K} :
    Clear w (d * width b) t z ↔ (Factory.studio.rig b w e).Zone d t z :=
  ⟨fun h => ⟨le_min_iff.mp h.1, h.2⟩, fun h => ⟨le_min_iff.mpr h.angle, h.time⟩⟩

theorem decode {a : Coord K} {d : K} (g : (r).Zone d 1.15 ((r).parse a)) (pos : 0 ≤ d) :
    Post b w e ((r).parse a) (v, (f).win.pos a) := by
  have st := l.zone_sight pos (clear_iff.mpr g)
  exact ⟨st, ((l.arm w e).cinch v |>.pos_parse (sheet st)).symm⟩

theorem clearance {a : Coord K}
    (h : 0 < (f).light a ∨ 0 < (f).flag a ∨ ∃ i, 0 < (f).haze i a) :
    (r).Zone 42 1.15 ((r).parse a) := by
  have cin := (l.arm w e).cinch v
  rcases h with h | h | ⟨_, h⟩
  · exact cin.ok.zone_mono (cin.light_clear h) (by karith) (by karith)
  · exact cin.ok.zone_mono (cin.flag_clear h) (by karith) (by karith)
  · exact cin.ok.zone_mono (cin.haze_clear h) (by karith) (by karith)

theorem flagged {a : Coord K}
    (h : 0 < (f).light a ∨ 0 < (f).flag a ∨ ∃ i, 0 < (f).haze i a) :
    flying b w (v, (f).win.pos a) :=
  let c := l.clearance h
  ⟨_, _, clear_iff.mpr c, (l.decode c (by karith)).place⟩

/-- A taper is near the end. -/
theorem taper {a : Coord K} (light : 0 < (f).light a) (shine : 0 < (f).shine a.1)
    (dim : (f).canvas a ≤ 0.94) :
    Post b w e ((r).parse a) (v, (f).win.pos a) ∧ 1.13 ≤ |((r).parse a).2| := by
  have cin := (l.arm w e).cinch v
  refine ⟨l.decode (l.clearance (.inl light)) (by karith), le_of_not_gt (fun h => ?_)⟩
  have ang : (r).inside 48.5 (((r).parse a).1 1) :=
    cin.ok.inside_mono (cin.shine_clear (l := a.1) shine) (by karith)
  have k := cin.canvas_at ⟨ang, h.le.trans (by karith)⟩
  rw [cin.ok.encode_parse] at k
  karith [k, dim]

/-! ## Taking walks -/

variable {k : Walk} {j : Roads.Track} {t : K}

theorem journey_post (a : Journey b w k j) (ht : t ∈ k.span) :
    Post b w j.south (j.z t) (k.trace t) :=
  ⟨l.zone_sight (by split <;> karith) (a.clear ht), a.place ht⟩

theorem journey [ArcTheory]
    (clear : ∀ t ∈ k.span, Clear w ((if k.swing then 42 else 38)*width b) 1.15 (j.z t))
    (out : Out w (leanRoom b) (j.z 0) j.rate)
    (follow : ∀ t ∈ k.span, k.run =ᶠ[nhdsZ t]
      fun u => Factory.studio.place b w j.south k.v (j.z u)) :
    Journey b w k j := by
  obtain ⟨lift, dif⟩ := (l.air w j.south k.v).along (l := j.label) (t := j.start) (d := j.rate)
    follow (fun t ht => broad (l.zone_sight (by split <;> karith) (clear t ht)))
  refine ⟨fun h => clear _ h, fun h => (of_eventually_nhdsZ (follow _ h)).symm, ?_,
    lift, fun h => (dif _ h).1, fun h => (dif _ h).2⟩
  intro t ht
  refine ⟨out.1, out.2.trans ?_⟩
  simp only [Roads.Track.z]
  karith [ht.1 * sq_nonneg j.rate]

omit l [Request] [Design] [Forecast] [Block] [Factory] [Grain] in
private theorem extent {d s m L : K} (a : |s+0*d| ≤ m) (b : |s+L*d| ≤ m)
    (h : t ∈ Icc 0 L) : |s+t*d| ≤ m := by
  obtain ⟨lo, hi⟩ := abs_le.mp a
  obtain ⟨left, right⟩ := abs_le.mp b
  rcases le_total 0 d with u|u
  · exact abs_le.mpr ⟨by karith [lo, h.1*u], by karith [right, h.2*u]⟩
  · exact abs_le.mpr ⟨by karith [left, h.2*u], by karith [hi, h.1*u]⟩

omit l [Request] [Design] [Forecast] [Block] [Factory] in
private theorem near_sheet (base : sight (j.z t)) (speed : |j.rate| ≤ 12) :
    ∀ᶠ u in nhdsZ t, j.z u ∈ Course.sheet p := by
  filter_upwards [disc_mem_nhdsZ 0] with u h
  refine ⟨(sheet base).1, ?_⟩
  change |j.start + u*j.rate| ≤ 1.158
  have small : |u-t| ≤ 0.0001 := by kettle [mem_disc.mp h]
  have start : |j.start + t*j.rate| ≤ 1.15 := base.2
  ksolve [small, speed, start]

private theorem journey_ends [ArcTheory]
    (clear : Clear w ((if k.swing then 42 else 38)*width b) 1.15 (j.z 0))
    (finish : |(j.z k.length).2| ≤ 1.15)
    (out : Out w (leanRoom b) (j.z 0) j.rate)
    (follow : ∀ t, j.z t ∈ Course.sheet p →
      k.run t = Factory.studio.place b w j.south k.v (j.z t)) :
    Journey b w k j := by
  have c (t : K) (ht : t ∈ k.span) :
      Clear w ((if k.swing then 42 else 38)*width b) 1.15 (j.z t) :=
    ⟨clear.1, extent clear.2 finish ht⟩
  exact l.journey c out (fun t h =>
    (near_sheet (l.zone_sight (by split <;> karith) (c t h)) out.1.2).mono (fun u => follow u))

/-! To parse an actual march, work out signed rate and tolerance. -/

private theorem rate_ok (a s : K) :
    let rate := (r).pace a
    let z := (r).time a s
    let gap := z - hoist p w a
    let δ := leanRoom b
    |rate| ∈ Icc 0.001 12 ∧
      (-(2*(r).ν) < s → -δ ≤ rate * gap) ∧
      (s < 2*(r).ν → -δ ≤ (-rate) * gap) := by
  intro rate z gap δ
  have band : rate ∈ Icc 0.05 12 := (r).pace_range _
  have eqn : gap = rate*s := add_sub_cancel_left _ _
  have cost : 2 * (r).ν * rate^2 ≤ δ := by
    show 2 * b.hall.d ^ SmoothBranching.ADS.s 269.9 * rate^2 ≤ b.hall.d ^ SmoothBranching.ADS.s 269
    ksolve (dial := l.dial) [band.1, band.2]
  rw [abs_of_pos (show 0 < rate by karith [band.1]), eqn]
  exact ⟨⟨by karith [band.1], band.2⟩,
    fun h => by karith [cost, h * sq_nonneg rate],
    fun h => by karith [cost, h * sq_nonneg rate]⟩

/-- Marching on a lit segment is a journey. -/
theorem march [ArcTheory] (day : Bool) {a : Launch K} {s t : K}
    (hs : 0 < (f).light (a, s)) (ht : 0 < (f).light (a, t))
    (side : (s < t ∧ 0 < (f).minus (a, s)) ∨ (t < s ∧ 0 < (f).plus (a, s))) :
    ∃ j, Journey b w (marching day v (f).win.pos a s t) j := by
  let d := if s < t then (r).pace (a 1) else -(r).pace (a 1)
  let j : Roads.Track := ⟨e, (r).unpack a, (r).time (a 1) s, d⟩
  let tick (u : K) := if s < t then s+u else s-u
  have parse (u) : j.z u = (r).parse (a, tick u) := by
    refine Prod.ext rfl ?_
    change (r).time (a 1) s + u*d = (r).time (a 1) (tick u)
    unfold Rig.time d tick
    split <;> karith
  have zero : j.z 0 = (r).parse (a, s) := by simp [parse, tick]
  have last : tick |t-s| = t := by
    unfold tick
    split
    · rename_i h
      rw [abs_of_pos (sub_pos.mpr h), add_sub_cancel]
    · rename_i h
      rw [abs_of_nonpos (sub_nonpos.mpr (not_lt.mp h))]
      karith
  have cin := (l.arm w e).cinch v
  refine ⟨j, l.journey_ends ?_ ?_ ?_ ?_⟩
  · rw [zero]
    exact clear_iff.mpr (l.clearance (.inl hs))
  · show |(j.z |t-s|).2| ≤ _
    rw [parse, last]
    exact (l.clearance (.inl ht)).time
  · rw [zero]
    rw [cin.minus, cin.plus] at side
    change Out w _ _ d
    obtain ⟨speed, mi, pl⟩ := l.rate_ok (w := w) (e := e) (a 1) s
    rcases side with ⟨lt, h⟩ | ⟨lt, h⟩
    · rw [show d = _ from ite_eq_left lt]
      exact ⟨speed, mi (cin.ok.minus_bound h)⟩
    · rw [show d = _ from ite_eq_right lt.not_gt]
      exact ⟨by rwa [abs_neg], pl (cin.ok.plus_bound h)⟩
  · intro u hu
    rw [parse] at hu ⊢
    exact cin.pos_parse hu

/-- To transport properties back to any prefix point, walk
from that point to the end. Swing is off. -/
theorem tail [ArcTheory] (day : Bool) {y : Param K}
    (clear : Clear w (38 * width b) 1.15 z)
    (hy : y ∈ route w z) (ne : y ≠ z) :
    ∃ k j, Journey b w k j ∧ 0 < k.length ∧ k.day = day ∧ k.v = v ∧
      k.run 0 = Factory.studio.place b w e v y ∧
      k.run k.length = Factory.studio.place b w e v z := by
  let g := hoist p w (z.1 1)
  have head : |g| ≤ 1.15 :=
    ((l.ok w e).start_abs (z.1 1)).trans (by karith)
  have first : |y.2| ≤ 1.15 := abs_le.mpr (uIcc_subset_Icc
    (show g ∈ Icc _ _ from abs_le.mp head) (abs_le.mp clear.2) hy.2)
  let len := |z.2-y.2|
  have pos : 0 < len := abs_pos.mpr (sub_ne_zero.mpr
    (fun eq => ne (Prod.ext hy.1 eq.symm)))
  obtain ⟨d, m, endpt, out⟩ :
      ∃ d : K, |d| = 1 ∧ y.2 + len*d = z.2 ∧ 0 ≤ d * (y.2-g) := by
    rcases mem_uIcc.mp (show y.2 ∈ uIcc g z.2 from hy.2) with ⟨s, t⟩ | ⟨t, s⟩
    · exact ⟨1, abs_one, by
        unfold len; rw [mul_one, abs_of_nonneg (sub_nonneg.mpr t), add_sub_cancel],
        by karith [s]⟩
    · exact ⟨-1, by simp, by unfold len; rw [abs_of_nonpos (sub_nonpos.mpr t)]; karith,
        by karith [s]⟩
  let j : Roads.Track := ⟨e, z.1, y.2, d⟩
  let run := fun t => Factory.studio.place b w e v (j.z t)
  have y0 : j.z 0 = y := Prod.ext hy.1.symm (by simp [j, Roads.Track.z])
  have z1 : j.z len = z := Prod.ext rfl endpt
  refine ⟨⟨run, len, day, v, false⟩, j,
    l.journey_ends ⟨clear.1, by rw [y0]; exact first⟩ ?_ ?_ (by intros; rfl),
    pos, rfl, rfl, congrArg (Factory.studio.place b w e v) y0,
    congrArg (Factory.studio.place b w e v) z1⟩
  · show |(j.z len).2| ≤ _
    rw [z1]
    exact clear.2
  · change |d| ∈ Icc _ _ ∧ _ ≤ d * ((j.z 0).2-g)
    rw [m, y0]
    exact ⟨⟨by karith, by karith⟩, (neg_nonpos.mpr (l.pow_pos _).le).trans out⟩

end Locker

/-! ## Paying for walks -/

variable [Peaks] [PiecerAll] [Iron]

structure Fleet (f : Aiming) (c : Coupon) : Prop extends Register f c, Music c where
  picks : Picks f c
  cast : Factory.studio.cast
  lock (d) : Locker (c.day d)
  hall (d) : (c.day d).hall = c.y.hall

namespace Fleet

variable {f : Aiming} {c : Coupon} (r : Fleet f c)
variable {d : Bool} {k : Walk} {j : Roads.Track} {t : K} {q : Query}
include r

theorem first : Locker c.y := r.lock false

theorem site (h : Post (c.day d) w e z x) : Site c.y.hall w e z x.2 := by
  rw [← r.hall d]
  exact h.site (r.lock d)

theorem landing (h : Post (c.day d) w e z x) (late : 1.13 ≤ |z.2|) (D W : Bool) :
    ∃ X : Token, X.role = .bridge ∧ X.Valid ∧ 19 ≤ value c X D W x := by
  have a := r.site h
  have i := a.landing late
  exact (r.deep x a.white (i.1.trans (by karith)) i.2).1 D W

theorem journey (k : Walk) (h : Step c w.token k) :
    ∃ j, Journey (c.day k.day) w k j :=
  r.picks.travels h

theorem balance (due : Due c q w.token) (n : x ∈ nudge c.y.hall q)
    (p : Post (c.day d) w e z x) :
    (reply c w.token q).D d x = depth w (z.1 1) := by
  rw [r.picks.D]
  exact ((r.spot due).range n p.sight p.place).2.2.1

theorem drift (due : Due c q w.token) (n : x ∈ nudge c.y.hall q) (d) :
    High 0 (((reply c w.token q).D false x - (reply c w.token q).D d x) / width c.y) := by
  have s := r.current due
  cases d
  · rw [sub_self, zero_div]; exact .zero
  · cases b : c.pair
    · rw [(s.solo b).1, sub_self, zero_div]; exact .zero
    · have i := s.drift b n
      rw [r.picks.E] at i
      rw [← neg_sub, neg_div]
      exact i.neg

/-- Wafer: fixed valuation up to drift, while in contact. -/
theorem wafer (due : Due c q w.token) (n : x ∈ nudge c.y.hall q)
    (p : Post (c.day d) w e z x) :
    High 0 (value c w.token false false x - tape (width c.y) (depth w (z.1 1))) := by
  rw [of_eventually_nhdsZ ((r.current due).value false false (by simp) n)]
  change High 0 (tape ((reply c w.token q).E false x) ((reply c w.token q).D false x) - _)
  rw [r.picks.E, ← r.balance due n p]
  exact tape_close (r.drift due n d)

theorem see_journey (h : Journey (c.day k.day) w k j) (a : Anchor c q) (rank : 8 ≤ q.rank)
    (time : t ∈ k.span) (n : k.trace t ∈ nudge c.y.hall q) :
    Due c q w.token := by
  apply r.view a rank n _ (h.place time)
  have clear := h.clear time
  exact ⟨(mul_le_mul_of_nonneg_right (by split <;> karith) (r.lock k.day).pos_width.le).trans
    clear.1, clear.2⟩

theorem see_on (h : Journey (c.day k.day) w k j) (o : On c w.token k q t) :
    Due c q w.token :=
  r.see_journey h o.anchor o.rank o.time (.inl o.pos.symm)

theorem walks [GenericAPI.SizeTheory] (hk : Step c w.token k) : Walks c w.token k := by
  have l := r.lock k.day
  obtain ⟨j, h⟩ := r.journey k hk
  refine ⟨h.lifts, h.hol, ?_, fun o => (r.see_on h o).scan, ?_,
    tape (width c.y) (depth w (j.label 1)), ?_⟩
  · intro t sw ht
    rw [r.picks.flag]
    exact ⟨_, _, by simpa only [ite_eq_left sw] using h.clear ht, h.place ht⟩
  · intro q t o
    refine ⟨1, one_pos, fun _ => rfl, ?_⟩
    rw [one_smul, r.picks.test, o.pos]
    refine ⟨k.day, j.south, j.z t, ?_, h.place o.time,
      j.rate, h.out o.time, (0, j.rate), ?_, (h.velocity o.time).symm⟩
    · have g := h.clear o.time
      have a := mul_nonneg (show 0 ≤ if k.swing then (42:K) else 38 by split <;> karith)
        l.pos_width.le
      exact ⟨(neg_nonpos.mpr (pow_nonneg tiny.pos.le 5)).trans (a.trans g.1), g.2⟩
    · rw [sub_self, Cart.size_zero]
      exact pow_nonneg tiny.pos.le _
  · intro q t o
    rw [o.pos]
    exact r.wafer (z := j.z t) (r.see_on h o) (.inl o.pos.symm) (l.journey_post h o.time)

theorem hop [ArcTheory] (d v w e) :
    Hop c w.token d v (Factory.studio.half (c.day d) w e v) where
  valid := r.cast.valid _
  flag g := by
    rw [r.picks.flag]
    exact (r.lock d).flagged g
  walk hs ht side := by
    rw [r.picks.walk]
    exact (r.lock d).march d hs ht side
  snag light shine _ dim _ W := by
    obtain ⟨p, late⟩ := (r.lock d).taper light shine dim
    obtain ⟨X, role, val, high⟩ := r.landing p late false W
    exact ⟨X, val, by rw [Token.rank, role]; exact (by decide : (6:ℤ) < 8), high⟩

end Fleet

omit [Peaks] [Iron] in
theorem half (h : Factory.studio.cast) (b : Brochure) (i v crop e) :
    ((Piecer.piece .wall).deckK b.print (b.ledger v) i).half crop e =
      Factory.studio.half b (.ofColor i) e v := by
  obtain ⟨_, h⟩ := h
  rw [h]
  rfl

omit [Peaks] [Iron] [Zoom] in
theorem token_of (h : Factory.studio.cast) (i e) :
    Zinc.token .wall i e = (Copy.ofColor i).token := by
  rw [Zinc.token, h.slot]; rfl

namespace Fleet

variable [ArcTheory] {f : Aiming} {c : Coupon} (r : Fleet f c)
include r

theorem funds [GenericAPI.SizeTheory] : Funded c .wall := by
  refine r.earns (fun _ _ h => r.walks h) ?_
  intro i _ d v crop e
  rw [token_of r.cast, half r.cast]
  exact r.hop ..

/-- Applying a walk-preservation property along a prefix. -/
theorem return_route {d : Bool} {U : Set K4}
    (keep : ∀ k, Step c w.token k → k.v = v → k.run k.length ∈ U → k.run 0 ∈ U)
    (clear : Clear w (38 * width (c.day d)) 1.15 z) :
    Factory.studio.place (c.day d) w e v z ∈ U →
      ∀ y ∈ route w z, Factory.studio.place (c.day d) w e v y ∈ U := by
  intro ok y hy
  rcases eq_or_ne y z with rfl | ne
  · exact ok
  obtain ⟨k, j, h, pos, day, v', head, last⟩ :=
    (r.lock d).tail (v := v) (e := e) d clear hy ne
  have step : Step c w.token k := by
    refine ⟨r.cast.valid _, pos, ?_⟩
    rw [r.picks.walk]
    exact ⟨j, by rwa [day]⟩
  have m := keep k step v'
  rw [head, last] at m
  exact m ok

end Fleet

end

open ZoomCalc Silo Zinc Roads Set
open Room (Pin)
open DSL (Coord Launch)

variable [Request] [Design] [Forecast] [Block] [Zoom] [Grain] [Factory]
variable [PiecerAll]

/-! ## Sleeve scores -/

abbrev vest (b : Brochure) (w : Copy) (v : K) :=
  (Piecer.piece .wall).sleeveK b.print (b.ledger v) w.slot

def score (b : Brochure) (w : Copy) (x : Pin) := (vest b w x.1).val false x.2

/-- Lower or higher side, well away from the middle. -/
def edge (a : K) (l : Bool) : Prop := if l then a ≤ 0.49*p else 0.71*p ≤ a

def marker (w : Copy) (z : Param K) :=
  min (depth w (z.1 1)) (1.14 - |z.2|)

/-- Access to scores via aperture depths. -/
structure Canvas (f : Aiming) (b : Brochure) : Prop extends Locker b where
  hem (w x) : (vest b w x.1).apron x.2 = score b w x
  bottom (w x) : -70 ≤ score b w x
  awake {w x} : -70 < score b w x → ∃ e z, Post b w e z x
  angle {w e z x} : Post b w e z x → f b w x = z.1 1
  formula {w e z x} : Post b w e z x → score b w x = tape (width b) (marker w z)
  probe_hol (w l x) : HolAt (probe f b w l) x
  germ {w e z x l} : Post b w e z x → |z.2| ≤ 1.13 → edge (z.1 1) l →
    score b w =ᶠ[nhdsZ x] fun y => tape (width b) (probe f b w l y)
  soft (w) {x y} : Price (b.slip.old * c 75) (y-x) → High 0 (score b w y - score b w x)

/-- Invariance and lifting. -/
structure Thread (b : Brochure) : Prop where
  lifts (w) : Lifts (score b w)
  echo {v v' t} : Wallet.Tick b v v' t → ∀ w x,
    score b w (v', AxK.shiftT t x) = score b w (v, x)

variable {f : Aiming} {b : Brochure} {w : Copy} {e : Bool} {z : Param K} {x : Pin}

section
omit [Request] [Design] [Forecast] [Block] [Factory] [PiecerAll]

theorem depth_bound (w : Copy) (a : K) : depth w a ≤ p := by
  have i := min_le_left (a-low p w) (high p w-a)
  have j := min_le_right (a-low p w) (high p w-a)
  unfold Roads.depth
  karith [i, j, (tiny.low_bd w).1, (tiny.high_bd w).2, tiny.pos]

theorem marker_eq (w : Copy) (time : |z.2| ≤ 1.13) :
    marker w z = depth w (z.1 1) :=
  min_eq_left ((depth_bound ..).trans (by karith [time, tiny.size]))

theorem low_depth {a : K} (w : Copy) (h : a ≤ 0.49*p) :
    depth w a = a-low p w :=
  min_eq_left (by karith [h, (tiny.high_bd w).1, (tiny.low_bd w).1, tiny.pos])

theorem high_depth {a : K} (w : Copy) (h : 0.71*p ≤ a) :
    depth w a = high p w-a :=
  min_eq_right (by karith [h, (tiny.high_bd w).2, (tiny.low_bd w).2, tiny.pos])

theorem edge_depth {a : K} {l : Bool} (w : Copy) (h : edge a l) :
    lip w l a = depth w a := by
  cases l
  · exact (high_depth w h).symm
  · exact (low_depth w h).symm

theorem edge_of {a : K} (h : depth w a ≤ 0.1*p) : ∃ l, edge a l := by
  rcases min_le_iff.mp h with h|h
  · exact ⟨true, show a ≤ 0.49*p by karith [h, (tiny.low_bd w).2, tiny.pos]⟩
  · exact ⟨false, show 0.71*p ≤ a by karith [h, (tiny.high_bd w).1, tiny.pos]⟩

end

omit [PiecerAll] in
theorem Locker.skinny (i : Locker b) : 100 * width b ≤ b.hall.d ^ s 272 := by
  karith [i.thin, i.pos_width]

namespace Canvas

variable (i : Canvas f b) (q : Post b w e z x)
include i q

theorem read (t : |z.2| ≤ 1.13) :
    score b w x = tape (width b) (depth w (z.1 1)) := by
  rw [i.formula q, marker_eq w t]

theorem gauge {l : Bool} (h : edge (z.1 1) l) : probe f b w l x = depth w (z.1 1) := by
  unfold probe
  rw [i.angle q, edge_depth w h]

theorem depth_ge {k : K} (lo : -70 < k) (high : k ≤ score b w x) :
    (50+k)*width b ≤ depth w (z.1 1) := by
  rw [i.formula q] at high
  exact (of_le_tape i.pos_width lo high).trans (min_le_left ..)

theorem clear (high : -12 ≤ score b w x) :
    Clear w (38 * width b) 1.15 z := by
  have g := i.depth_ge q (by karith) high
  exact ⟨by karith [g], q.time⟩

theorem paint (t : |z.2| ≤ 1.13) (rich : b.hall.d ^ s 272 ≤ depth w (z.1 1)) :
    19 ≤ score b w x := by
  rw [i.read q t]
  exact le_tape i.pos_width (by karith) (by karith [i.skinny, i.pos_width, rich])

end Canvas

/-! ## Light layout -/

open Gulf

omit [PiecerAll] in
theorem Locker.layout (i : Locker b) (q : Post b w e z x) (dial) :
    Sites b w.token.rank x.2 dial := by
  have a := q.site i
  have rank : w.token.rank ≠ 3 := by change (8:ℤ) ≠ 3; decide
  have step : 4 * b.hall.d ^ s 630 ≤ b.hall.level x.2 :=
    le_trans (by ksolve (dial := i.dial) []) a.level
  refine ⟨?_, ?_, fun _ => ?_, fun k => False.elim (rank k), fun _ => step⟩
  · karith [step, i.lip, i.pow_pos (s 630)]
  · have size : |Hall.radius x.2 - 3| ≤ 0.01 :=
      abs_le.mpr ⟨by karith [a.radius.1], by karith [a.radius.2]⟩
    exact max_le (by karith [size]) (by karith [a.off])
  · karith [step, i.mouth, i.pow_pos (s 630)]

variable [Peaks] [Iron] {c : Coupon}

theorem Fleet.port [AlmanacTables] [Bell] [Desk] [Calendar] (r : Fleet f c)
    (d : Bool) (i : Canvas f (c.day d))
    (rate : c.pair → (c.day d).slip.old * SmoothBranching.ADS.c 75 ≤ c.y.slip.x * SmoothBranching.ADS.c 100)
    (X : Token) (valid : X.Valid) (role : X.role = .wall) :
    Dock c d X := by
  obtain ⟨w, rfl⟩ := r.cast.tokens role valid
  constructor
  · intro x lit _ _
    rcases lit with h|h
    · rw [r.picks.flag] at h
      obtain ⟨_, _, p, _⟩ := i.flying_post h
      exact i.layout p _
    · change -11 ≤ score (c.day d) w x at h
      obtain ⟨_, _, p⟩ := i.awake (lt_of_lt_of_le (by karith) h)
      exact i.layout p _
  · intro x y pair close _ a _ hx
    change D.Geo.AtLeast (score (c.day d) w x) a at hx
    change D.Geo.AtLeast (score (c.day d) w y) a
    kettle [hx, i.soft w ((mem_disc.mp close).price.mono (rate pair))]

/-! ## Matching at a tip -/

open Wallet

variable [Loom]

/-- Two sets of charts to be matched on a mask. -/
structure Pairing (f : Aiming) (c g : Coupon) (v u : K) (P : Panel) (a : ℝ) : Prop where
  fleet : Fleet f c
  glaze : Glaze c v P a
  left (d) : Canvas f (c.day d)
  right (d) : Canvas f (g.day d)
  compare (d w) : Compare Factory.studio (c.day d) (g.day d) w v u
  silver : Silvering c g v u P a

namespace Pairing

variable {g : Coupon} {v u : K} {P : Panel} {a : ℝ} [ArcTheory]
  (h : Pairing f c g v u P a) {d : Bool} {x : K4}
include h

private theorem route_nom (hx : x ∈ mask c.y v P a)
    (q : Post (c.day d) w e z (v, x))
    (clear : Clear w (38 * width (c.day d)) 1.15 z) (y) (hy : y ∈ route w z) :
    (c.day d).nom v =ᶠ[nhdsZ (Factory.studio.place (c.day d) w e v y)] (g.day d).nom u := by
  apply h.glaze.nom h.silver d
  have place : Factory.studio.place (c.day d) w e v z = x := q.place
  exact h.fleet.return_route
    (fun _ step kv finish => h.glaze.back step kv finish 0 ⟨le_rfl, step.length.le⟩)
    clear (by rwa [place]) y hy

private theorem transfer (hx : x ∈ mask c.y v P a)
    (q : Post (c.day d) w e z (v, x))
    (clear : Clear w (38 * width (c.day d)) 1.15 z) :
    Post (g.day d) w e z (u, x) := by
  have iso : Sighting e e .ident 0 0 := fun _ _ => by rw [sway_zero]; simp
  have k := of_eventually_nhdsZ ((h.compare d w).follow iso q.band
    (fun y hy => (h.route_nom hx q clear y hy).symm.mono (fun z hz => by simpa)))
  simp only [slide_zero, sway_zero] at k
  have hall : (c.day d).hall = (g.day d).hall := congrArg Ticket.hall (h.silver.ticket d)
  refine ⟨q.sight, ?_⟩
  change flip e (cart _ (Factory.studio.chart (g.day d) w e u z)) = x
  rw [k, ← hall]
  exact q.place

private theorem sleeve (hx : x ∈ mask c.y v P a)
    (live : -12 ≤ score (c.day d) w (v, x)) :
    score (c.day d) w (v, x) = score (g.day d) w (u, x) := by
  obtain ⟨_, _, q⟩ := (h.left d).awake (lt_of_lt_of_le (by karith) live)
  have other := h.transfer hx q ((h.left d).clear q live)
  have same : width (c.day d) = width (g.day d) :=
    congrArg (fun t : Ticket => t.slip.width.wide) (h.silver.ticket d)
  rw [(h.left d).formula q, (h.right d).formula other, same]

private theorem half_tip (hx : x ∈ mask c.y v P a) {z : Coord K}
    (showing : (Factory.studio.half (c.day d) w e v).Shows z)
    (place : (Factory.studio.half (c.day d) w e v).win.pos z = x) :
    (Factory.studio.half (c.day d) w e v).Tip (Factory.studio.half (g.day d) w e u) z := by
  subst x
  have l := h.fleet.lock d
  have zone := (l.ok w e).zone_mono
    (l.clearance (showing.imp_right Or.inl)) (show (38:K) ≤ 42 by karith) le_rfl
  have q := l.decode (v := v) zone (by karith)
  have tip := (h.compare d w).tip (h.silver.ticket d) q.sheet
    (h.route_nom hx q (Locker.clear_iff.mpr zone))
  rwa [(l.ok w e).encode_parse] at tip

theorem test : Test c g v u P a .wall := by
  have act := h.fleet.cast
  constructor
  · intro X x _ role valid hx high
    obtain ⟨w, rfl⟩ := act.tokens role valid
    exact le_of_eq (congrArg _ (h.sleeve (d := true) (w := w) hx high))
  · intro d A B role same Aday Bday _ x hx e z showing place
    have b := same.role.symm.trans role
    constructor
    · rw [act.half role, Aday] at showing place ⊢
      rw [act.half b, Bday, ←same.color]
      exact h.half_tip hx showing place
    · rw [act.band role, act.band b]
      have eq := congrArg Ticket.print same.ticket
      dsimp only
      rw [eq]

end Pairing

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Springs
