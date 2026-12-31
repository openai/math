module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Kettle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetCoin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetClasp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Zinc.FacetLeap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetHail

/-!
# Galley

Tools in paying the dossier of `Coin`, especially over
the high ridge. See ADS `rgeo`.

* Polar and collar calculations, cap protections.
* Bundle convenient assumptions (`Purse`) for working with movements,
  zones and rewards (a "rich" coupon).
* The price lids and window argument we will use to control chamber
  movements near the ridge.
* The scout, descent and movement comparison proving the
  chamber dossier of the year of opening.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Kettle
open Ultra ZoomCalc Silo Room

section

open Zinc AxK Room.CapStage

variable [Zoom]
local notation "Loc" => KV 4

/-! ## Small parameters -/

section
variable [Grain]

theorem pp : 0 < p := by kettle [Grain.pos]

theorem epos : 0 < ep := by kettle [Grain.ep_pos]

omit [Zoom] in
theorem grainReal : Grain.ep ≤ Grain.p ∧ Grain.p ^ 2 ≤ Grain.ep := by
  have h : Grain.p ≤ 1 := Grain.tiny.trans (by norm_num)
  simp only [Grain.ep]
  refine ⟨?_, ?_⟩
  · exact mul_le_of_le_one_left Grain.pos.le ((Real.sqrt_le_one).mpr h)
  rw [sq]
  exact mul_le_mul_of_nonneg_right
    (Real.le_sqrt_of_sq_le (pow_le_of_le_one Grain.pos.le h (by decide))) Grain.pos.le

omit [Zoom] in
/-- Parameters on a real scale; slack here gives halo slack in K. -/
theorem crumbs : Grain.p ≤ 1 / 1000000 ∧ Grain.ep ≤ Grain.p ∧
    Grain.p ^ 10 ≤ Grain.ep / 10000 ∧ Grain.p ^ 30 ≤ Grain.p ^ 10 ∧ 0 < Grain.p ^ 30 := by
  have h : Grain.p ≤ 1 := Grain.tiny.trans (by norm_num)
  refine ⟨Grain.tiny.trans (by norm_num), grainReal.1, ?_,
    pow_le_pow_of_le_one Grain.pos.le h (by decide), pow_pos Grain.pos _⟩
  rw [div_eq_mul_one_div, show 10 = 2 + 8 from rfl, pow_add]
  exact mul_le_mul grainReal.2 ((pow_le_of_le_one Grain.pos.le h (by decide)).trans
    (Grain.tiny.trans (by norm_num))) (pow_nonneg Grain.pos.le _) Grain.ep_pos.le

end

/-! ## Polar equations -/

theorem ray_eq_z (x : Loc) : Zones.ray x 3 = sdir x 2 := by rfl

theorem lat_eq {x : Loc} (hx : 2 ≤ srad x) : Zinc.lat x = sdir x 2 := by
  rw [Zinc.lat]
  change x 3 / max 2 (srad x) = (srad x)⁻¹ * x 3
  rw [max_eq_right hx, div_eq_inv_mul]

section
variable [Grain]

theorem u_nonneg (x : Loc) : 0 ≤ u x :=
  div_nonneg (K.sqrt_nonneg _) pp.le

variable [AxK.Theory] {x : Loc}

omit [Grain] in
theorem axis_eq (hx : 0 < srad x) :
    1 - (sdir x 2) ^ 2 = (Polaris.u x) ^ 2 := by
  change 1 - ((srad x)⁻¹ * x 3) ^ 2 = (cylrad x / srad x) ^ 2
  kettle (units := [hx]) [srad_sq' x]

theorem u_mul (hx : 0 < srad x) : u x * p = Polaris.u x := by
  rw [u, div_mul_cancel₀ _ pp.ne', ray_eq_z, axis_eq hx]
  exact K.sqrt_sq (div_nonneg (cylrad_nonneg _) hx.le)

theorem u_sq (hx : 0 < srad x) : (u x) ^ 2 = CapStage.lat p x := by
  rw [u, ray_eq_z, CapStage.lat, div_pow, axis_eq hx,
    K.sq_sqrt (sq_nonneg _)]

theorem hood_iff {r : ℝ} (hr : 0 ≤ r) (hx : 0 < srad x) :
    hood p r x ↔ Zones.capped (u x) r := by
  rw [hood, ← u_sq hx]
  constructor
  · intro h s hs
    have e := h (s ^ 2) (pow_lt_pow_left₀ hs hr (by decide))
    rw [map_pow] at e
    exact le_of_sq_le_sq e (by kettle [hr, hs])
  · intro h s hs
    have hs' := (sq_nonneg _).trans hs.le
    have er : r < Real.sqrt s := Real.lt_sqrt_of_sq_lt hs
    have e := pow_le_pow_left₀ (u_nonneg x) (h _ er) 2
    rwa [← map_pow, Real.sq_sqrt hs'] at e

theorem polar_level {r : ℝ} (hx : 0 < srad x) :
    Zones.capped (u x) r ↔ Polaris.LEstd (Polaris.u x) (K.real r * p) := by
  rw [← u_mul hx]
  kettle (units := [pp]) [Grain.pos, crumbs.1]

/-- The cut is flat near the pole. -/
theorem cut_flat_polar [Peaks] (hx : 2 ≤ srad x) (hu : u x ≤ 0.39) :
    cut x = 0.116 - 0.32 * ep := by
  have hz : (1 - (Zinc.lat x) ^ 2) / p ^ 2 ≤ 0.39 ^ 2 := by
    rw [lat_eq hx]
    change CapStage.lat p x ≤ _
    rw [← u_sq (by kettle [hx])]
    exact pow_le_pow_left₀ (u_nonneg x) hu _
  rw [cut, shape]
  rw [max_eq_left]
  · kettle
  kettle [hz]

theorem cylindrical (hx : 0 < srad x) : cylrad x = u x * p * srad x := by
  rw [u_mul hx, Polaris.u, div_mul_cancel₀ _ hx.ne']

end

theorem radius_high [AxK.Theory] {x y : Loc} {a : ℝ} (h : High a (y - x)) :
    High a (srad y - srad x) := by
  obtain ⟨_, lt, h⟩ := h
  exact (price_srad_sub h).high lt

theorem u_high [Grain] [AxK.Theory] {x y : Loc} (h : High 0 (y - x))
    (hx : 2 ≤ srad x) : High 0 (u y - u x) := by
  have r := radius_high h
  have hx' : 0 < srad x := by kettle [hx]
  have hy : 0 < srad y := by kettle [hx, r]
  have low : Low 0 (srad y) := by intro h; kettle [hx, r, h]
  have low' : Low 0 p := by intro h; kettle [h, Grain.pos]
  have b : Price 0 (Polaris.u x) :=
    Price.one.of_le (div_nonneg (cylrad_nonneg _) hx'.le)
      ((div_le_one hx').mpr (cylrad_le _))
  obtain ⟨_, lt, h⟩ := h
  have a := (price_cylrad_sub h).high lt
  have d := b.mul_high r
  rw [add_zero] at d
  have e := ((a.sub d).div low).div low'
  simp only [sub_zero] at e
  convert e using 1
  kettle (units := [pp, hy, hx']) [cylindrical hx', cylindrical hy, u_mul hx' * (srad y - srad x)]

/-! ## Moving radially -/

def raise (x : Loc) (s : K) : Loc := x + s • Zones.ray x

theorem ray_eq (x : Loc) : Zones.ray x = dr x := by
  ext i
  refine Fin.cases ?_ (fun _ => ?_) i
  · change (srad x)⁻¹ * 0 = 0
    rw [mul_zero]
  rfl

theorem raise_spatial (x : Loc) (s : K) (i : Fin 3) :
    raise x s i.succ = (1 + s * (srad x)⁻¹) * x i.succ := by
  change x i.succ + s * ((srad x)⁻¹ * x i.succ) = _
  kettle

theorem raise_zero (x : Loc) : raise x 0 = x := by rw [raise, zero_smul, add_zero]

section
variable [AxK.Theory] {x : Loc} (hx : 2 ≤ srad x) {s : K} (hs : 0 ≤ s)
include hx hs

theorem raise_radius : srad (raise x s) = srad x + s := by
  have xp : 0 < srad x := by kettle [hx]
  apply (sq_eq_sq₀ (srad_nonneg _) (add_nonneg xp.le hs)).mp
  rw [srad_sq]
  change raise x s (Fin.succ 0) ^ 2 + raise x s (Fin.succ 1) ^ 2 + raise x s (Fin.succ 2) ^ 2 = _
  rw [raise_spatial, raise_spatial, raise_spatial]
  change ((1 + s * (srad x)⁻¹) * x 1) ^ 2 + ((1 + s * (srad x)⁻¹) * x 2) ^ 2 +
    ((1 + s * (srad x)⁻¹) * x 3) ^ 2 = _
  kettle (units := [xp])
    [srad_sq x * (1 + s * (srad x)⁻¹) ^ 2]

theorem raise_r : 2 ≤ srad (raise x s) := by kettle [raise_radius hx hs, hx, hs]

theorem raise_ray : Zones.ray (raise x s) = Zones.ray x := by
  have xp : 0 < srad x := by kettle [hx]
  have yp : 0 < srad (raise x s) := by kettle [raise_r hx hs]
  rw [ray_eq, ray_eq]
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  change (srad _)⁻¹ * raise x s i.succ = (srad x)⁻¹ * x i.succ
  kettle (units := [xp, yp])
    [raise_radius hx hs * x i.succ, raise_spatial x s i]

theorem raise_u [Grain] : u (raise x s) = u x := by rw [u, u, raise_ray hx hs]

theorem raise_peak [Grain] [Peaks] : Zinc.peak (raise x s) = Zinc.peak x := by
  rw [Zinc.peak, Zinc.peak, lat_eq hx, lat_eq (raise_r hx hs),
    ← ray_eq_z, ← ray_eq_z, raise_ray hx hs]

end

/-! ## Arena smallness and annular exclusions -/

variable [Request] [Design] [Block] [Grain]

/-- Some numeric smallness assumptions. Away from the main and
satellite spots we're free of the geographical charges. -/
structure Sound (h : Hall K) : Prop where
  s_pos : 0 < h.s
  tiny : h.s ≤ 1 / 1000000
  d_pos : 0 < h.d
  small : h.d ≤ p ^ 30 / 1000
  main {x} : h.level x ≤ 2 * h.d ^ s 630 →
    h.R x ∈ Set.Icc 0.004 0.006 ∧ |x 3| ≤ 0.1 ∧ h.off x ≤ -1
  satellite {x} : -1 ≤ h.off x →
    h.R x ∈ Set.Icc 0.004 0.006 ∧ |x 3| ≤ 0.1

/-- The annular charge and satellite are far (with extra margin). -/
def free (h : Hall K) (x : Loc) : Prop :=
  2 * h.d ^ s 630 < h.level x ∧ h.off x ≤ -1

namespace Sound
variable {h : Hall K} (g : Sound h) {x : Loc}
include g

theorem revenue (x : Loc) : h.R x * h.s = srad x - 3 :=
  div_mul_cancel₀ _ g.s_pos.ne'

/-- Away from the exclusion spots. -/
theorem free_of (e : h.R x ∉ Set.Icc 0.004 0.006 ∨ |x 3| > 0.1) : free h x := by
  constructor
  · by_contra! h
    kettle [e, g.main h]
  by_contra! h
  kettle [e, g.satellite h.le]

theorem high_free (e : 0.03 ≤ h.R x) : free h x :=
  g.free_of (.inl (by kettle [e]))

theorem low_free (e : h.R x ≤ 0.001) : free h x :=
  g.free_of (.inl (by kettle [e]))

theorem shell (e : |h.R x| ≤ 1) : srad x ∈ Set.Icc 2.99 3.01 := by
  have b := abs_le.mp e
  kettle [b * g.s_pos, g.revenue x, g.tiny]

theorem polar_free [AxK.Theory] (e : u x ≤ 1) : free h x := by
  apply g.free_of
  by_contra! hn
  have r := g.shell (x := x) (by kettle [hn.1])
  have p0 : 0 < srad x := by kettle [r]
  have c : cylrad x ≤ 0.1 := by
    kettle [cylindrical p0, e * pp * r, crumbs.1 * r]
  kettle [srad_sq' x, r * r, c * cylrad_nonneg x, (abs_le.mp hn.2) * (abs_le.mp hn.2)]

theorem dust (n : ℕ) (hn : 0 < n := by eprice []) :
    0 < h.d ^ n ∧ h.d ^ n ≤ p ^ 30 / 1000 :=
  ⟨pow_pos g.d_pos _, (pow_le_of_le_one g.d_pos.le (by kettle [g.small, crumbs])
    hn.ne').trans g.small⟩

theorem finer (i j : ℕ) (he : i < j := by eprice []) :
    h.d ^ j ≤ h.d ^ i / 10000 := by
  have hp := pow_pos g.d_pos i
  have hq : h.d ^ j ≤ h.d ^ (i + 1) :=
    pow_le_pow_of_le_one g.d_pos.le (by kettle [g.small, crumbs]) he
  rw [pow_succ] at hq
  have h0 : h.d ≤ 1 / 10000 := by kettle [g.small, crumbs]
  kettle [hq, hp * h0]

theorem far_free (hx : free h x) : h.d ^ s 630 < h.level x := by
  kettle [hx, g.dust (s 630)]

end Sound

variable [Forecast] [PiecerAll] [Iron]

namespace Sleet
omit [Block] [Grain]
variable {e : Coupon} {X : Token} {w : Walk}

theorem wet (h : Sleet e X w) {t : K} (ht : t ∈ w.span) : Wet e X (w.trace t) :=
  ⟨w.day, .inl (h.flag t ht)⟩

theorem left (h : Sleet e X w) : 0 ∈ w.span := ⟨le_rfl, h.step.length.le⟩

theorem right (h : Sleet e X w) : w.length ∈ w.span := ⟨h.step.length.le, le_rfl⟩

end Sleet

variable [Peaks] [Press] [Loom] [Facia]
/-! ## Paying with the sleeves -/

abbrev breadth (b : Brochure) := b.slip.width.wide

/-- A coupon ready to use, with annual and numerical facts and
the movement and location credentials. -/
structure Purse (e : Coupon) : Prop extends Sound e.y.hall, Rich e, Gold e where
  hail (r) : Hail e r
  frame : FrameSafe e.y
  place : e.z.hall = e.y.hall
  atlas (d v) : (e.day d).atlas v =
    Zinc.atlas e.y.hall (breadth (e.day d)) (fun X => sleeve e X d v) cut
  treat (d v) : reliefX (e.day d) v =
    Zinc.treat e.y.hall (breadth (e.day d)) ((e.day d).atlas v)
  wedge (x) : cut x ≤ Zinc.peak x - p ^ 30
  wide (d) : 0 < breadth (e.day d) ∧ High 0 (breadth (e.day d))
  slimmer : e.pair → breadth e.z ≤ breadth e.y / 100
  early : e.y.slip.age = 0 →
    ExactPrice 1 e.y.hall.d ∧ ExactPrice T.sVal e.y.hall.s ∧
    ExactPrice (s 274) (breadth e.y) ∧
    T.sVal + s 302 < e.y.slip.x * c 99.9
  live {d v j x} : alive (e.day d) v j x →
    ∃ X : Token, X.role.rank = j ∧ X.Valid ∧ (Iron.get e X).flag d (v, x)
  sway {d v j x y} : sways (e.day d) v j x y →
    x = y ∨ ∃ X w, X.role.rank = j ∧ Sleet e X w ∧ w.day = d ∧ w.v = v ∧
      w.run 0 = x ∧ w.run w.length = y
  buried {d v j x} : snag (e.day d) v j x → far e.y.hall x →
    ∀ wide, ∃ X : Token, X.Valid ∧ X.rank ≤ 8 ∧
      19 ≤ value e X false wide (v, x)

/-! ## Using the local tests -/

namespace Purse
variable {e : Coupon} (g : Purse e)
include g

variable {X Y : Token}

theorem salt : Salt e := (g.hail .wall).1

theorem promontory : Promontory := (g.hail .wall).2.1

theorem pole (hx : X.Valid) (hr : 9 ≤ X.rank) :
    Caplock e X ∧ Narrow e X := by
  refine g.hail .pole X ?_ hx
  unfold Token.rank at hr
  revert hr
  cases X.role <;> decide

theorem wall (hx : X.Valid) (hr : X.rank = 8) :
    Caplock e X ∧ Twinward e X ∧ Ice e X ∧ Torch e X ∧ PairHail e X := by
  refine (g.hail .wall).2.2 X ?_ hx
  unfold Token.rank at hr
  revert hr
  cases X.role <;> decide

theorem first (hx : X.Valid) (hr : X.rank ≤ 5) :
    Inland e X ∧ Below e X := by
  unfold Token.rank at hr
  cases h : X.role <;> rw [h] at hr
  · exact g.hail .rim _ h hx
  · exact g.hail .fly _ h hx
  · exact g.hail .arc _ h hx
  all_goals exfalso; revert hr; decide

theorem mid (hx : X.Valid) (h6 : 6 ≤ X.rank) (h7 : X.rank ≤ 7) :
    Inland e X ∧ Torch e X ∧ PairHail e X := by
  have hor : X.role = .bridge ∨ X.role = .mate := by
    unfold Token.rank at h6 h7
    revert h6 h7
    cases X.role <;> decide
  rcases hor with h | h
  · exact g.hail .bridge X h hx
  · exact g.hail .mate X h hx

theorem inland (hx : X.Valid) (h7 : X.rank ≤ 7) : Inland e X := by
  by_cases h : X.rank ≤ 5
  · exact (g.first hx h).1
  exact (g.mid hx (by omega) h7).1

theorem slow (hx : X.Valid) (h6 : 6 ≤ X.rank) (h8 : X.rank ≤ 8) :
    Torch e X ∧ PairHail e X := by
  by_cases h : X.rank ≤ 7
  · exact (g.mid hx h6 h).2
  exact (g.wall hx (by omega)).2.2.2

theorem glare (hx : X.Valid) (rx : X.rank ∈ Set.Icc 6 8)
    (hy : Y.Valid) (ry : Y.rank ∈ Set.Icc 6 8) (ne : X ≠ Y) :
    Glare e X Y := by
  rcases le_total Y.rank X.rank with h | h
  · exact ((g.slow hx rx.1 rx.2).2 _ hy ry.1 h ne).1
  exact ((g.slow hy ry.1 ry.2).2 _ hx rx.1 h ne.symm).2

theorem lock (hx : X.Valid) (h8 : 8 ≤ X.rank) : Caplock e X := by
  by_cases h : X.rank = 8
  · exact (g.wall hx h).1
  exact (g.pole hx (by omega)).1

theorem settle {x} (hx : X.Valid) (hw : Wet e X x) : Settled e.y.hall X x.2 := by
  obtain ⟨d, h⟩ := hw
  exact g.located hx d false x h.symm

theorem below {x} (hx : X.Valid) (h8 : X.rank ≤ 8) (hw : Wet e X x) :
    e.y.hall.R x.2 < Zinc.peak x.2 + e.y.hall.d ^ s 271.7 := by
  apply (g.settle hx hw).top
  unfold Token.rank at h8
  revert h8
  cases X.role <;> decide

theorem wet_shell {x} (hx : X.Valid) (hw : Wet e X x) :
    srad x.2 ∈ Set.Icc 2.99 3.01 :=
  g.shell (by kettle [(g.settle hx hw).annulus])

/-- A polar pencil drops out near the high ridge away from the poles. -/
theorem wet_polar {x} (hx : X.Valid) (hw : Wet e X x)
    (hu : 0.599 ≤ u x.2)
    (high : Zinc.peak x.2 - e.y.hall.d ^ s 262 ≤ e.y.hall.R x.2) :
    X.rank ∈ Set.Icc 6 8 := by
  constructor
  · by_contra! h
    exact high.not_gt ((g.first hx (by omega)).2 _ hw)
  by_contra! h
  obtain ⟨up, narrow⟩ := (g.pole hx (by omega)).2 x hw
  have peak := g.promontory x.2 ⟨hu, up⟩ (g.wet_shell hx hw)
  kettle [narrow, peak, high, g.dust (s 262), crumbs]

variable {w : Walk}

theorem walks (h : Sleet e X w) : Walks e X w := (g.slot h.step.valid).walk h.step

theorem along (h : Sleet e X w) {t} (ht : t ∈ w.span) :
    srad (w.run t) ∈ Set.Icc 2.99 3.01 :=
  g.wet_shell h.step.valid (h.wet ht)

/-- Retaining a cap at the start. -/
theorem cap_start [AxK.Theory] {r} (hr : r ∈ Set.Icc (0.6 : ℝ) 0.636)
    (h : Sleet e X w) (ha : e.y.slip.age = 0 ∨ Snow e w)
    {t} (ht : t ∈ w.span) (hc : hood p r (w.run t)) : hood p r (w.run 0) := by
  rw [hood_iff (by kettle [hr]) (by kettle [g.along h ht])] at hc
  rw [hood_iff (by kettle [hr]) (by kettle [g.along h h.left])]
  have hrk : 8 ≤ X.rank := by
    by_contra! h8
    have hi : 0.67 < u (w.run t) := g.inland h.step.valid (by omega) (w.trace t) (h.wet ht)
    kettle [hc, hi, hr]
  exact g.lock h.step.valid hrk w h ha _ hr t ht hc

theorem earlier (h : Sleet e X w) {a} (ha : a ∈ fees) {j : ℤ} (hj : 4 ≤ j)
    (hy : w.run w.length ∈ lee e.y w.v j a) {t} (ht : t ∈ w.span) :
    w.run t ∈ lee e.y w.v j a :=
  g.movement h.step h.swing ha hj t ht _ ⟨ht.2, le_rfl⟩ hy

theorem center {x : Pin} {j : ℤ} {a : ℝ}
    (hx : x.2 ∈ lee e.y x.1 j a) :
    Zones.capped (cost e j false false x) a := by
  rw [← g.through j false x]
  exact hx.2

theorem snow (h : Sleet e X w)
    (hy : w.run w.length ∈ lee e.y w.v 9 10) : Snow e w := by
  intro t ht hu
  have hx := g.earlier h (by constructor <;> norm_num) (by decide) hy ht
  apply g.anchor
  · exact {
      rank := by change 9 ∈ Set.Icc (3 : ℤ) 9; constructor <;> decide
      far := .inl hx.1
      high := fun _ => .inr ⟨by change (8 : ℤ) ≤ 9; decide,
        show |srad (w.run t) - 3| ≤ 0.45 by kettle [g.along h ht],
        show u (w.run t) ≤ 0.68 by kettle [hu]⟩
      wide := by intro f; cases f }
  · have E := g.center (x := w.trace t) hx
    change Zones.capped (cost e 9 false false (w.trace t)) _
    kettle [E]

/-- Security and clearance on the caps. -/
theorem harbor [AxK.Theory] (v : K) {b r : ℝ} (hb : b ∈ Set.Icc 0.26 0.39)
    (hr : r ∈ Set.Icc 0.6 0.636) :
    Harbor e v (cap b r) := by
  have ang {x} (h : x ∈ cap b r) : u x ≤ 0.67 := by
    obtain ⟨hbelt, h⟩ := h
    rw [hood_iff (by kettle [hr]) (by kettle [hbelt, hb])] at h
    kettle [h, hr]
  have free_cap {x} (hx : x ∈ cap b r) : free e.y.hall x :=
    g.polar_free (by kettle [ang hx])
  exact {
    secure := by
      intro d j x y sway hy hn
      obtain rfl | ⟨X, w, rfl, h, rfl, rfl, rfl, rfl⟩ := g.sway sway
      · exact hy
      exact ⟨by kettle [g.along h h.left, hb],
        g.cap_start hr h (hn.imp_right (g.snow h)) h.right hy.2⟩
    expires := by
      intro d j hj x hx halive
      obtain ⟨X, rfl, hxv, flag⟩ := g.live halive
      have rk : X.rank ≤ 7 := by
        change X.role.rank.val < 8 at hj
        unfold Token.rank; omega
      exact (ang hx).not_gt (g.inland hxv rk (v, x) ⟨d, .inl flag⟩)
    high := fun hx => g.far_free (free_cap hx)
    off := fun hx => (free_cap hx).2 }

/-! ## High landmarks -/

variable {x : Loc}

/-- Profile of the cut, which will also control price variations at
the twin. -/
theorem cut_profile : Profile e.y Zinc.cut := by
  have he : back e.y 0 = Zinc.cut := by
    funext x
    rw [back]
    change _ - (Brochure.atlas (e.day false) 0).sep x = _
    rw [g.atlas]
    exact sub_sub_cancel ..
  rw [← he]
  exact g.frame.back _

/-- The cut, peak and clearance gap. -/
theorem coast (x : Loc) :
    Zinc.peak x ∈ Set.Icc (0.116 + 0.46 * ep) 0.245 ∧
    cut x ∈ Set.Icc 0.115 (Zinc.peak x - p ^ 30) := by
  refine ⟨⟨?_, (g.frame.peak.range x).2⟩, (g.cut_profile.range x).1, g.wedge x⟩
  rw [Zinc.peak, Peaks.peakK]
  kettle

theorem patch_cap [AxK.Theory] (hx : x ∈ patch e.y) : u x ≤ 0.662 := by
  obtain ⟨hx, h⟩ := hx
  have hr := g.shell (x := x) (by kettle [hx, crumbs])
  have hp : 0 < srad x := by kettle [hr]
  kettle (units := [pp, hp]) [cylindrical hp, h]

theorem patch_gap (hx : x ∈ patch e.y) :
    e.y.hall.R x < Zinc.peak x - p ^ 30 := by
  kettle [hx.1, g.coast x, crumbs]

/-! ## High ridge over the wide zone -/

theorem wide_zone {v : K} (hx : x ∈ Wallet.zone e.y v .wide 10) :
    Zinc.peak x - e.y.hall.d ^ s 271.7 < e.y.hall.R x :=
  g.clear (a := 10) (d := false) (x := (v, x)) (P := .wide)
    (by constructor <;> norm_num) hx

theorem wide_high {v : K} (hx : x ∈ Wallet.zone e.y v .wide 10) :
    0.113 ≤ e.y.hall.R x ∧ 3 ≤ srad x := by
  have lo : 0.113 ≤ e.y.hall.R x := by
    kettle [g.wide_zone hx, g.coast x, crumbs, g.dust (s 271.7)]
  exact ⟨lo, by kettle [g.revenue x, lo * g.s_pos]⟩

end Purse
end

section

/-! ## Price lids -/
variable [Zoom]

/-- Positive part to price `p`. -/
def Under (p : ℝ) (x : K) := Price p (max x 0)

namespace Under

variable {p q : ℝ} {x y : K}

theorem priced (h : Price p x) : Under p x := by
  rcases le_total x 0 with le|ge
  · rw [Under, max_eq_right le]
    exact Price.zero
  rwa [Under, max_eq_left ge]

theorem drop (h : Under p x) (le : q ≤ p) : Under q x :=
  Price.mono h le

theorem down (h : Under p x) (hy : y ≤ x) : Under p y :=
  Price.of_le h (le_max_right _ _) (max_le_max hy le_rfl)

theorem of_nonpos (hy : y ≤ 0) : Under p y :=
  down (priced Price.zero) hy

theorem add (h : Under p x) (g : Under p y) : Under p (x + y) :=
  down (priced (Price.add h g))
    (add_le_add (le_max_left _ _) (le_max_left _ _))

theorem deform (h : Under p x) (hy : Price p (y - x)) : Under p y := by
  simpa only [sub_add_cancel] using add (priced hy) h

theorem split (h : Under p x) (g : Under p (-x)) : Price p x := by
  rcases le_total x 0 with le|ge
  · rwa [Under, max_eq_left (neg_nonneg.mpr le), price_neg_iff] at g
  rwa [Under, max_eq_left ge] at h

theorem leiff : Under p x ↔ ∀ q, q < p → x < mon q := by
  rw [Under, price_mon_all_iff, abs_of_nonneg (le_max_right _ _)]
  simp only [max_lt_iff, mon_pos, and_true]

theorem pos (h : ¬ Under p x) : 0 < x :=
  lt_of_not_ge (fun le => h (of_nonpos le))

end Under

section Mean

variable [IntegrationTheory] {p : ℝ} {f : K → K}

/-- With positive growth into a priced lid and starting above zero, the
initial value and the length must be priced too. -/
theorem glare_growth {a b : K} (hab : a ≤ b) (hl : LiftsOn f (Set.Icc a b))
    (hf : ∀ x ∈ Set.Ioo a b, ∃ y, HasDifZ f x 1 y ∧ 0 < y ∧ Low 0 y)
    (ha : 0 ≤ f a) (hb : Under p (f b)) : Under p (f a) ∧ Under p (b - a) := by
  rcases hab.eq_or_lt with rfl|hab
  · exact ⟨hb, .of_nonpos (by simp)⟩
  choose! y g pos low using hf
  obtain ⟨x, hx, e⟩ := mean_valueZ hab hl g
  have hab' : f a ≤ f b :=
    sub_nonneg.mp (e.symm ▸ mul_nonneg (pos x hx).le (sub_nonneg.mpr hab.le))
  refine ⟨hb.down hab', ?_⟩
  have h0 : Price p (f b - f a) := Price.of_le hb (sub_nonneg.mpr hab')
    ((sub_le_self _ ha).trans (le_max_left _ _))
  refine Under.priced ?_
  simpa only [sub_zero, e, mul_div_cancel_left₀ _ (pos x hx).ne'] using h0.div (low x hx)

/-- Strictly downward with order zero slope on a segment. -/
structure Fall (f : K → K) (l : K) : Prop where
  len : 0 ≤ l
  lifts : LiftsOn f (Set.Icc 0 l)
  steep (x) : x ∈ Set.Icc 0 l → ∃ y, HasDifZ f x 1 y ∧ y < 0 ∧ ExactPrice 0 y

variable {l : K}

theorem Fall.average (h : Fall f l) : ∃ y, 0 < y ∧ ExactPrice 0 y ∧ f 0 - f l = y * l := by
  rcases h.len.eq_or_lt with e|hl
  · exact ⟨mon 0, mon_pos _, ExactPrice.mon _, by rw [←e]; simp⟩
  choose! y g neg price using h.steep
  obtain ⟨x, hx, e⟩ := mean_valueZ hl h.lifts (fun _ hx => g _ (Set.Ioo_subset_Icc_self hx))
  have hx' := Set.Ioo_subset_Icc_self hx
  refine ⟨-y x, neg_pos.mpr (neg _ hx'), (price _ hx').neg, ?_⟩
  rw [sub_zero] at e
  rw [neg_mul, ←e, neg_sub]

theorem Fall.lid (h : Fall f l) (hbot : f l ≤ 0) (hl : Under p l) :
    Under p (f 0) := by
  obtain ⟨y, _, py, e⟩ := h.average
  have pl := hl.split (Under.of_nonpos (neg_nonpos.mpr h.len))
  have p0 : Price p (f 0 - f l) := by
    rw [e]; simpa only [zero_add] using py.price.mul pl
  exact (Under.of_nonpos hbot).deform p0

theorem Fall.hot (h : Fall f l) (hbot : 0 ≤ f l) (hl : ¬ Under p l) :
    ¬ Under p (f 0) := by
  intro h0
  obtain ⟨y, pos, py, e⟩ := h.average
  have pd : Price p (f 0 - f l) :=
    Price.of_le h0 (by rw [e]; exact mul_nonneg pos.le h.len)
      ((sub_le_self _ hbot).trans (le_max_left _ _))
  refine hl (.priced ?_)
  simpa only [e, mul_div_cancel_left₀ _ pos.ne', sub_zero] using pd.div py.low

end Mean

/-- Use an increasing function until price `r` of motion or the end
of the walk. If the initial value is too expensive, we can rule out
both alternatives. -/
theorem repel [IntegrationTheory] {p q r : ℝ} (hr : r < q)
    {a b : K} (ab : a ≤ b) (f : K → K) (hot : ¬ Under p (f a))
    (window : ∀ u ∈ Set.Icc a b, Price r (u - a) →
      LiftsOn f (Set.Icc a u) ∧
      (∀ x ∈ Set.Ioo a u, ∃ y, HasDifZ f x 1 y ∧ 0 < y ∧ Low 0 y) ∧
      Under q (f u) ∧ (u = b → Under p (f u))) :
    False := by
  by_cases h : b - a ≤ mon r
  · have hp := (ExactPrice.mon r).price.of_le (sub_nonneg.mpr ab) h
    obtain ⟨l, m, _, end_⟩ := window b ⟨ab, le_rfl⟩ hp
    exact hot (glare_growth ab l m (Under.pos hot).le (end_ rfl)).1
  · have ha : a + mon r ∈ Set.Icc a b :=
      ⟨le_add_of_nonneg_right (mon_pos r).le, le_sub_iff_add_le'.mp (le_of_not_ge h)⟩
    obtain ⟨l, m, cool, _⟩ := window _ ha
      (by rw [add_sub_cancel_left]; exact (ExactPrice.mon r).price)
    have small := (glare_growth ha.1 l m (Under.pos hot).le cool).2
    rw [add_sub_cancel_left] at small
    exact lt_irrefl _ (Under.leiff.mp small r hr)

/-- A last window over budget: if we started with an overly
expensive deficit, we can find an entry like it from which the
larger budget suffices for the rest of the walk. -/
theorem last_window [IntegrationTheory] [GenericTheory] {p q : ℝ} {a b : K} {f : K → K}
    (qp : q < p) (ab : a ≤ b) (hl : LiftsOn f (Set.Icc a b))
    (ha : ¬ Under p (f a)) (hb : Under p (f b)) :
    ∃ t ∈ Set.Icc a b, ¬ Under p (f t) ∧ ∀ s ∈ Set.Icc t b, Under q (f s) := by
  rw [Under.leiff] at ha
  push Not at ha
  obtain ⟨r, rp, hr⟩ := ha
  obtain ⟨v, hv, vp⟩ := exists_between (max_lt rp qp)
  obtain ⟨rv, qv⟩ := max_lt_iff.mp hv
  obtain ⟨w, vw, wp⟩ := exists_between vp
  have cheap := Under.priced (ExactPrice.mon v).price
  obtain ⟨t, ht, ft, lock⟩ := Zinc.lastLeap ab hl
    (Under.leiff.mp (.priced (ExactPrice.mon w).price) v vw)
    ((Under.leiff.mp cheap r rv).le.trans hr)
    (Under.leiff.mp hb w wp).le
  refine ⟨t, ⟨ht.1, ht.2.le⟩, fun h => ft.1.not_gt (Under.leiff.mp h w wp), ?_⟩
  intro s hs
  have low := (cheap.drop qv.le).down ft.2
  rcases hs.1.eq_or_lt with rfl | le
  · exact low
  exact low.down (lock s ⟨le, hs.2⟩).le

end

/-!
# Keeping to the shelf

Protection along ruling motions of the upper chamber in the opening
year. In particular we control the positive height deficit from
the high ridge at a specific price, by also looking at a larger
window. See ADS `rgeo` on the separating geometry.
-/

open Zinc AxK Room.CapStage

local notation "Loc" => KV 4
variable [Zoom]

/-! ## Along short segments and radials -/

theorem travel [IntegrationTheory] {p : ℝ} {a b : K} (ab : a ≤ b)
    (h : Price p (b - a)) {f : K → K} (hl : LiftsOn f (Set.Icc a b))
    (hf : ∀ t ∈ Set.Icc a b, ∃ y, HasDifZ f t 1 y ∧ Price 0 y) :
    Price p (f b - f a) := by
  rcases ab.eq_or_lt with rfl|ab
  · rw [sub_self]; exact Price.zero
  choose! y hd hy using hf
  obtain ⟨t, ht, e⟩ := mean_valueZ ab hl (fun _ ht => hd _ (Set.Ioo_subset_Icc_self ht))
  simpa only [e, zero_add] using (hy t (Set.Ioo_subset_Icc_self ht)).mul h

def up (h : Hall K) (x : Pin) (r : K) : Pin :=
  (x.1, raise x.2 (r * h.s))

theorem up_zero (h : Hall K) (x : Pin) : up h x 0 = x := by
  simp [up, raise_zero]

theorem up_lifts (h : Hall K) (x : Pin) : Lifts (up h x) :=
  (LiftsOn.const _).pair ((LiftsOn.const _).add ((LiftsOn.id.mul (.const _)).smul (.const _)))

theorem up_deriv (h : Hall K) (x : Pin) (r : K) :
    HasDifZ (up h x) r 1 (0, h.s • Zones.ray x.2) := by
  refine (HasDifZ.const _).pair ?_
  simpa using! (HasDifZ.const x.2).add
    (((HasDifZ.id (x := r) (v := 1)).mul (.const h.s)).smul (.const (Zones.ray x.2)))

section
variable [AxK.Theory]

theorem lifts_R (h : Hall K) : Lifts h.R := by
  unfold Hall.R
  simp only [div_eq_mul_inv]
  exact (model_srad.lifts.sub (.const _)).mul (.const _)

theorem hol_R (h : Hall K) {x : Loc} (hx : 2 ≤ srad x) : HolAt h.R x := by
  have l : Low 0 (srad x) := by intro h; kettle [hx, h]
  have a : HolAt srad x := ⟨_, hol_srad l⟩
  unfold Hall.R
  simp only [div_eq_mul_inv]
  exact (a.sub (.const _)).mul (.const _)

theorem up_R {h : Hall K} (hs : 0 < h.s) {x : Pin} (hx : 2 ≤ srad x.2)
    {r} (hr : 0 ≤ r) : h.R (up h x r).2 = h.R x.2 + r := by
  change (srad (raise x.2 _) - 3) / _ = (srad x.2 - 3) / _ + _
  rw [raise_radius hx (mul_nonneg hr hs.le)]
  kettle (units := [hs])

end

/-- A cost for motions, including in radial units. -/
def Nearby (h : Hall K) (p : ℝ) (x y : Pin) : Prop :=
  Price p (y.2 - x.2) ∧ Price p (h.R y.2 - h.R x.2)

namespace Nearby
variable {h : Hall K} {p : ℝ} {x y z : Pin}

theorem symm (b : Nearby h p x y) : Nearby h p y x := by
  simpa only [Nearby, neg_sub] using And.intro b.1.neg b.2.neg

theorem trans (a : Nearby h p x y) (b : Nearby h p y z) : Nearby h p x z := by
  simpa only [Nearby, sub_add_sub_cancel] using And.intro (b.1.add a.1) (b.2.add a.2)

theorem radial [AxK.Theory] (hs : 0 < h.s) (ps : Price 0 h.s) (hx : 2 ≤ srad x.2)
    {r} (hr : 0 ≤ r) (pr : Price p r) : Nearby h p x (up h x r) := by
  constructor
  · rw [up, raise, ray_eq]
    simpa using! (pr.mul ps).smul (price_dr x.2)
  rw [up_R hs hx hr, add_sub_cancel_left]
  exact pr

end Nearby

variable [Request] [Design] [Forecast] [Block]
variable [Grain] [Peaks] [PiecerAll] [Iron] [Loom] [Facia] [Press]

/-- Survey allowance for the center at which we ask about a shelf.
The billed chamber comes much deeper into the footprint. -/
abbrev lookout (h : Hall K) := h.d ^ s 271.7

def gap (h : Hall K) (x : Loc) := Zinc.peak x + lookout h - h.R x

def scout (h : Hall K) (x : Pin) := up h x (gap h x.2)

/-- Prices of interest, through which we can protect a cabin.
We study at prices down to s 258 (stay in nudge), s 261
(cost envelope) to prove claims at these prices. -/
abbrev ticket := Set.Icc (s 263 : ℝ) (s 265 : ℝ)

namespace Purse
variable {e : Coupon} (g : Purse e)
include g
local notation "H" => e.y.hall

variable (age : e.y.slip.age = 0)
include age

theorem stamp (n : ℕ) : ExactPrice n ((H).d ^ n) := by
  simpa only [mul_one] using! (g.early age).1.pow n

theorem cheap {p : ℝ} {x : K} (a : Price p x) (n : ℕ)
    (lt : n < p := by eprice []) : |x| ≤ (H).d ^ n := by
  simpa only [abs_of_pos (pow_pos g.d_pos n)] using
    ((a.high lt).abs_lt (g.stamp age n).low).le

theorem cheap_pos {p : ℝ} {x : K} (a : Under p x) (n : ℕ)
    (lt : n < p := by eprice []) : x ≤ (H).d ^ n :=
  (le_max_left x 0).trans ((le_abs_self _).trans (g.cheap age a n lt))

theorem nudge_of [GenericTheory] {x y}
    (h : Nearby H (s 258) x y) : y ∈ spanAt e x := by
  have c : Price (s 258) (Cart.size (Hall.spatialPart (y.2 - x.2))) :=
    Cart.price_size.mpr (price_pi_iff.mpr (fun _ => h.1.apply _))
  exact .inr (.inr ⟨rfl, (le_abs_self _).trans (g.cheap age c (s 255)), g.cheap age h.2 (s 255)⟩)

section
/-! ## A scout at zero gap -/

omit age

/-- Query site at the scout height. -/
structure Clear (h : Hall K) (y : Pin) : Prop where
  level : h.R y.2 = Zinc.peak y.2 + lookout h
  lat : 0.599 ≤ u y.2

variable {y : Pin} {X Y : Token}

theorem too_high (hy : Clear H y) (hx : X.Valid) (d) : value e X d false y < -60 := by
  by_contra! h
  have w : Wet e X y := ⟨d, .inr h⟩
  have rank := g.wet_polar hx w hy.lat
    (by rw [hy.level]; unfold lookout; kettle [g.dust (s 271.7), g.dust (s 262)])
  exact (g.below hx rank.2 w).ne hy.level

theorem clear_top (hy : Clear H y) : Top H (long 9 y) := by
  refine ⟨rfl, ?_⟩
  change cut y.2 - 2 * (H).d ^ s 272 ≤ (H).R y.2
  rw [hy.level]; unfold lookout
  kettle [g.wedge y.2, g.dust (s 271.7), g.dust (s 272), crumbs]

theorem lookout_anchor (hy : Clear H y) : Anchor e (long 9 y) := by
  have dom : Domain e (long 9 y) := {
    rank := by change (9 : ℤ) ∈ Set.Icc 3 9; constructor <;> decide
    far := .inl (g.far_free (g.high_free (x := y.2) (by
      rw [hy.level]; unfold lookout; kettle [g.coast y.2, g.dust (s 271.7), crumbs]))).le
    high := fun _ => .inl (g.clear_top hy)
    wide := by intro h; cases h }
  refine ⟨dom, ?_⟩
  intro X hx r sol
  have a : 19 ≤ value e X false false y := (g.slot hx).solid dom r sol
  kettle [g.too_high hy hx false, a]

/-- A returned depth is positive/negative at high/low values. -/
theorem depth_sign (high : Tall e X y) (d) {z} (hz : z ∈ spanAt e y) :
    (19 ≤ value e X d false z → 0 ≤ dep e X y d z) ∧
    (value e X d false z < -60 → dep e X y d z ≤ 0) := by
  have c := (g.slot high.due.valid).current high.due
  obtain ⟨_, k⟩ := c.value d false (by intro h; cases h) hz
  have v : value e X d false z =
    min 30 (max (-70) (dep e X y d z / (reply e X (long 9 y)).E d z - 50)) :=
    k mem_disc_self
  rw [v]
  kettle (units := [c.pos d hz])

abbrev mids : Set ℤ := Set.Icc 6 8

variable [AxK.Theory] {x : Pin}

/-- A window-priced site; scoutable. -/
structure Shelf (h : Hall K) (x : Pin) : Prop where
  radius : 2 ≤ srad x.2
  lat : 0.599 ≤ u x.2
  pos : 0 ≤ gap h x.2
  cost : Under (s 261) (gap h x.2)

theorem site (f : Shelf H x) : Clear H (scout H x) := by
  have b := mul_nonneg f.pos g.s_pos.le
  have p : Zinc.peak (up H x (gap H x.2)).2 = Zinc.peak x.2 := raise_peak f.radius b
  constructor
  · rw [scout, up_R g.s_pos f.radius f.pos, p, gap]; kettle
  · exact (raise_u f.radius b).symm ▸ f.lat

theorem nearby_up (f : Shelf H x) {r} (hr : r ∈ Set.Icc 0 (gap H x.2)) :
    Nearby H (s 258) x (up H x r) := by
  have ps : Price 0 (H).s := Price.one.of_le g.s_pos.le (by kettle [g.tiny])
  exact .radial g.s_pos ps f.radius hr.1
    ((Price.of_le f.cost hr.1 (hr.2.trans (le_max_left _ _))).mono (by eprice []))

theorem nearby (f : Shelf H x) : Nearby H (s 258) (scout H x) x :=
  (g.nearby_up f ⟨f.pos, le_rfl⟩).symm

include age

theorem tall_site (f : Shelf H x)
    (valid : X.Valid) (m : X.rank ∈ mids)
    {z} (hz : z ∈ spanAt e (scout H x)) (w : Wet e X z) :
    Tall e X (scout H x) := by
  have k := g.site f
  have rank : X.rank ≤ (long 9 (scout H x)).rank := m.2.trans (show (8 : ℤ) ≤ 9 from by decide)
  refine ⟨age, ⟨valid, rank, g.lookout_anchor k, ?_⟩, g.clear_top k, k.lat⟩
  obtain ⟨d, h⟩ := w
  refine ⟨z, hz, d, ?_⟩
  rcases h with h|h
  · exact .inr (.inr h)
  exact .inl ⟨false, (by intro h; cases h), by kettle [h]⟩

variable [ArcTheory] [GenericTheory]

/-- Descending depth all the way up the scout segment; need not
be the site where we began asking. -/
theorem descending (f : Shelf H x) (mid : X.rank ∈ mids) (hi : Tall e X y)
    (near : Nearby H (s 258) y x)
    {r} (hr : r ∈ Set.Icc 0 (gap H x.2)) (d) :
    Fall (fun t => dep e X y d (up H x t)) r := by
  have n : Set.MapsTo (up H x) (Set.Icc 0 r) (spanAt e y) :=
    fun _ ht => g.nudge_of age (near.trans (g.nearby_up f ⟨ht.1, ht.2.trans hr.2⟩))
  have c := (g.slot hi.due.valid).current hi.due
  refine ⟨hr.1, (c.depth_lift d).comp ((up_lifts H x).restrict _) n, ?_⟩
  intro t ht
  have down := (g.slow hi.due.valid mid.1 mid.2).1.radial y hi _ (n ht) d
  have ray : Zones.ray (up H x t).2 = Zones.ray x.2 :=
    raise_ray f.radius (mul_nonneg ht.1 g.s_pos.le)
  rw [ray] at down
  exact ⟨_, (up_deriv H x t).comp (c.depth d (n ht)), down⟩

variable [IntegrationTheory]

/-- A ceiling: by the time we reach the scout height, depth is
negative. -/
theorem lid {p : ℝ} (f : Shelf H x) (mid : X.rank ∈ mids) (hi : Tall e X y)
    (near : Nearby H (s 258) y x) (cheap : Under p (gap H x.2)) (d) :
    Under p (dep e X y d x) := by
  have n := g.nudge_of age (near.trans (g.nearby f).symm)
  have k := (g.depth_sign hi d n).2 (g.too_high (g.site f) hi.due.valid d)
  simpa only [up_zero] using!
    (g.descending age f mid hi near ⟨f.pos, le_rfl⟩ d).lid k cheap

/-- If gap costs too much, there is some slot with high-cost depth
(in the positive part). -/
theorem winner {p : ℝ} (hp : p ∈ ticket) (f : Shelf H x)
    (hot : ¬ Under p (gap H x.2)) (d) :
    ∃ X : Token, X.rank ∈ mids ∧ Tall e X (scout H x) ∧
      ¬ Under p (dep e X (scout H x) d x) := by
  let r := gap H x.2 - (lookout H + lookout H)
  have big : ¬ Under p r := by
    intro h
    have c : Under p (lookout H) :=
      .priced ((g.stamp age _).price.mono (hp.2.trans (by eprice [])))
    exact hot ((h.add (c.add c)).down (by dsimp [r]; kettle))
  have hr : r ∈ Set.Icc 0 (gap H x.2) :=
    ⟨(Under.pos big).le, sub_le_self _ (add_nonneg (pow_pos g.d_pos _).le (pow_pos g.d_pos _).le)⟩
  let z := up H x r
  have rr := mul_nonneg hr.1 g.s_pos.le
  have lat : 0.599 ≤ u z.2 := f.lat.trans (raise_u f.radius rr).ge
  have pk : Zinc.peak z.2 = Zinc.peak x.2 := raise_peak f.radius rr
  have height : (H).R z.2 = Zinc.peak z.2 - (H).d ^ s 271.7 := by
    rw [pk, up_R g.s_pos f.radius hr.1]
    dsimp [r, gap, lookout]; kettle
  have roof : Zinc.roof H z.2 :=
    ⟨by kettle [g.wedge z.2, g.dust (s 271.7), height], height.le⟩
  obtain ⟨X, v, c, _⟩ := g.roof (x := z) roof d false
  have wet : Wet e X z := ⟨d, .inr (by kettle [c])⟩
  have m := g.wet_polar v wet lat (by
    kettle [height, g.finer (s 262) (s 271.7), g.dust (s 262)])
  have j := g.nearby f
  have n := g.nudge_of age (j.trans (g.nearby_up f hr))
  have tall := g.tall_site age f v m n wet
  refine ⟨X, m, tall, ?_⟩
  simpa only [up_zero] using!
    (g.descending age f m tall j hr d).hot ((g.depth_sign tall d n).1 c) big

/-! ## Staying on top -/

section

variable {w : Walk} (m : Sleet e X w) (lat : ∀ t ∈ w.span, 0.599 ≤ u (w.run t))
variable (mx : X.rank ∈ mids)

include m lat mx

omit [GenericTheory] in
theorem by_time {p : ℝ} {a b : K} (ha : a ∈ w.span) (hb : b ∈ Set.Icc a w.length)
    (pr : Price p (b - a)) : Nearby H p (w.trace a) (w.trace b) := by
  have velocity := ((g.slow m.step.valid mx.1 mx.2).1.motion w m age lat).1
  have sub : Set.Icc a b ⊆ w.span := Set.Icc_subset_Icc ha.1 hb.2
  have lift := (g.walks m).regular.mono sub
  constructor
  · refine price_pi_iff.mpr fun i => travel hb.1 pr (lift.apply i) ?_
    intro t h
    exact ⟨_, (((g.walks m).hol (sub h)).hasDifZ 1).apply i, (velocity _ (sub h)).1.apply i⟩
  refine travel hb.1 pr (lift.post (lifts_R H)) ?_
  intro t h
  have two : 2 ≤ srad (w.run t) := by kettle [g.along m (sub h)]
  exact ⟨_, ((hol_R H two).comp ((g.walks m).hol (sub h))).hasDifZ 1, (velocity _ (sub h)).2⟩

/-- Taking the smaller budget from the endpoint all the way back
through a window. Probe at the window's start; compare the winning
slot. -/
theorem take_back {p : ℝ} (hp : p ∈ ticket) {a} (ha : a ∈ w.span)
    (shelves : ∀ t ∈ Set.Icc a w.length, Shelf H (w.trace t))
    (cool : Under p (gap H (w.run w.length))) : Under p (gap H (w.run a)) := by
  by_contra hot_gap
  have v := m.step.valid
  have f := shelves a ⟨le_rfl, ha.2⟩
  obtain ⟨Y, my, ty, hot⟩ := g.winner age hp f hot_gap w.day
  let z := scout H (w.trace a)
  have near := g.nearby f
  have n := g.nudge_of age near
  have tx := g.tall_site age f v mx n (m.wet ha)
  by_cases ne : X = Y
  · -- Own depth is essentially constant across the probes.
    subst Y
    obtain ⟨δ, wafer⟩ := ((g.slow v mx.1 mx.2).1.motion w m age lat).2
    have j := shelves _ ⟨ha.2, le_rfl⟩
    have l := g.nearby j
    have u := g.nudge_of age l
    have t := g.tall_site age j v mx u (m.wet m.right)
    have diff := (wafer _ tx a ha n).sub (wafer _ t _ m.right u)
    rw [sub_sub_sub_cancel_right] at diff
    exact hot ((g.lid age j mx t l cool _).deform (diff.price.mono (hp.2.trans (by eprice []))))
  -- The other depth strictly increases within the nudge; the Scout lid
  -- forces us to stay in there.
  refine repel (show (s 258 : ℝ) < s 261 by eprice []) ha.2
    (fun t => dep e Y z w.day (w.trace t)) hot ?_
  intro b hb pr
  have sub : Set.Icc a b ⊆ w.span := Set.Icc_subset_Icc ha.1 hb.2
  have map : Set.MapsTo w.trace (Set.Icc a b) (spanAt e z) := by
    intro t ht
    apply g.nudge_of age
    exact near.trans (g.by_time age m lat mx ha ⟨ht.1, ht.2.trans hb.2⟩
      (pr.of_le (sub_nonneg.mpr ht.1) (sub_le_sub ht.2 le_rfl)))
  have c := (g.slot ty.due.valid).current ty.due
  have j := shelves b hb
  have l := near.trans (g.by_time age m lat mx ha hb pr)
  refine ⟨(c.depth_lift w.day).comp ((LiftsOn.const _).pair ((g.walks m).regular.mono sub)) map,
    ?_, g.lid age j my ty l j.cost _, ?_⟩
  · intro t ht
    have h := Set.Ioo_subset_Icc_self ht
    have d : HasDifZ w.trace t 1 (0, w.velocity t) :=
      (HasDifZ.const _).pair (((g.walks m).hol (sub h)).hasDifZ 1)
    exact ⟨_, d.comp (c.depth w.day (map h)),
      g.glare v mx ty.due.valid my ne z tx ty w m t (sub h) (map h)⟩
  · rintro rfl
    exact g.lid age j my ty l cool _

end

omit [IntegrationTheory] [ArcTheory] [GenericTheory] [AxK.Theory] in
theorem height {z : Loc} {p : ℝ} (low : Under p (gap H z))
    (n : ℕ) (lt : n < p) :
    Zinc.peak z - (H).d ^ n ≤ (H).R z := by
  have c := g.cheap_pos age low n lt
  unfold gap lookout at c
  kettle [c, g.dust (s 271.7)]

theorem sticky {p : ℝ} (hp : p ∈ ticket)
    {w} (m : Sleet e X w) (lat : ∀ t ∈ w.span, 0.599 ≤ u (w.run t))
    (cool : Under p (gap H (w.run w.length))) :
    Under p (gap H (w.run 0)) := by
  have v := m.step.valid
  have mx := g.wet_polar v (m.wet m.right) (lat _ m.right)
    (g.height age cool _ (lt_of_lt_of_le (by eprice []) hp.1))
  by_contra hot
  have lift : Lifts (gap H) :=
    (g.frame.peak.lifts.add (.const _)).sub (lifts_R H)
  have qp : (s 261 : ℝ) < p := lt_of_lt_of_le (by eprice []) hp.1
  obtain ⟨a, ha, hot, tail⟩ :=
    last_window qp m.step.length.le ((g.walks m).regular.post lift) hot cool
  refine hot (g.take_back age m lat mx hp ha ?_ cool)
  intro t ht
  have h : t ∈ w.span := ⟨ha.1.trans ht.1, ht.2⟩
  exact ⟨show 2 ≤ srad (w.run t) by kettle [g.along m h], lat _ h,
    sub_nonneg.mpr (g.below v mx.2 (m.wet h)).le, tail t ht⟩

end

/-! ## Billing the two chambers -/

variable {z : Loc → K} (bill : IsTop e.y.hall z)
include bill

omit age in
theorem offset {x} (hx : |srad x - 3| ≤ 0.45) :
    z x + gap H x ∈ Set.Icc (5 * (H).d ^ s 270) ((H).d ^ s 269) := by
  rw [gap, lookout, Zinc.peak, lat_eq (by kettle [hx])]
  kettle [bill x hx, g.finer (s 270) (s 271.7), g.finer (s 269) (s 270), g.dust (s 271.7)]

theorem billing {x} (hx : |srad x - 3| ≤ 0.45) {q : ℝ} (hq : q ∈ ticket) :
    Under q (- z x) ↔ Under q (gap H x) := by
  have c := g.offset bill hx
  have h := (g.stamp age (s 269)).price.mono (hq.2.trans (by eprice []))
  exact ⟨fun a => (a.add (.priced h)).down (by kettle [c]),
    fun a => a.down (by kettle [c, g.dust (s 270)])⟩

theorem height' {x} (hx : |srad x - 3| ≤ 0.45) {q : ℝ} (hq : q ∈ ticket)
    (hz : Under q (- z x)) :
    Zinc.peak x - (H).d ^ s 262 ≤ (H).R x :=
  g.height age ((g.billing age bill hx hq).mp hz) _ (lt_of_lt_of_le (by eprice []) hq.1)

theorem clear_patch {x} (hx : |srad x - 3| ≤ 0.45) {q : ℝ} (hq : q ∈ ticket)
    (hz : Under q (- z x)) : x ∉ patch e.y := by
  intro h
  kettle [g.height' age bill hx hq hz, g.patch_gap h, g.dust (s 262)]

variable [AxK.Theory] [ArcTheory] [GenericTheory] [IntegrationTheory]

theorem cabin (v : K) {b r q : ℝ} (hb : b ∈ Set.Icc 0.26 0.39)
    (hr : r ∈ Set.Icc 0.6 0.636) (hq : q ∈ ticket) :
    Cabin e v {x | belt b x ∧ (hood p r x ∨ Under q (- z x))} := by
  have height {x} (hx : belt b x) (hz : Under q (- z x)) :=
    g.height' age bill (x := x) (by kettle [hx, hb]) hq hz
  have freeHeight {x} (hx : belt b x) (hz : Under q (- z x)) : free H x :=
    g.high_free (by kettle [height hx hz, g.coast x, g.dust (s 262), crumbs])
  have cap := g.harbor v hb hr
  refine {
    secure := ?_
    expires := ?_
    high := fun hx => hx.2.elim (fun h => cap.high ⟨hx.1, h⟩) (fun h => g.far_free (freeHeight hx.1 h))
    off := fun hx => hx.2.elim (fun h => cap.off ⟨hx.1, h⟩) (fun h => (freeHeight hx.1 h).2) }
  · intro d j x y sway hy
    obtain rfl | ⟨X, w, _, m, _, _, rfl, rfl⟩ := g.sway sway
    · exact hy
    refine ⟨by kettle [g.along m m.left, hb], ?_⟩
    by_cases h : hood p r (w.run 0)
    · exact .inl h
    have out t (ht : t ∈ w.span) : ¬ hood p r (w.run t) :=
      fun k => h (g.cap_start hr m (.inl age) ht k)
    have end_ := hy.2.resolve_left (out _ m.right)
    have pay t (ht : t ∈ w.span) :=
      g.billing age bill (x := w.run t) (by kettle [g.along m ht]) hq
    refine .inr ((pay _ m.left).mpr (g.sticky age hq m ?_ ((pay _ m.right).mp end_)))
    intro t ht
    have n := out t ht
    rw [hood_iff (by kettle [hr]) (by kettle [g.along m ht])] at n
    kettle [n, hr]
  · rintro d j hj x ⟨hx, h|high⟩ alive
    · exact cap.expires d j (hj.trans (by decide)) ⟨hx, h⟩ alive
    obtain ⟨X, rfl, v', flag⟩ := g.live alive
    have rank : X.rank ≤ 5 := by
      change X.role.rank.val < 6 at hj
      unfold Token.rank; omega
    exact (height hx high).not_gt ((g.first v' rank).2 (v, x) ⟨d, .inl flag⟩)

/-- Chamber dossier for the year of opening. -/
theorem roof_card (v : K) : Roof e v z := by
  have hp : (s 265 : ℝ) ∈ ticket := ⟨by eprice [], le_rfl⟩
  have hl : (s 263 : ℝ) ∈ ticket := ⟨le_rfl, hp.1⟩
  refine {
    upper := g.cabin (b := 0.385) (r := 0.625) (q := s 265) age bill v (by kettle) (by kettle) hp
    loft := g.cabin (b := 0.387) (r := 0.636) (q := s 263) age bill v (by kettle) (by kettle) hl
    height := ?_
    patch_polar := ?_
    sleeve := ?_
    cold := ?_
    high := ?_ }
  · rintro x ⟨hx, h⟩
    refine h.imp_right fun hz => ?_
    have low := (g.billing age bill (x := x) (by kettle [hx]) hp).mp hz
    rw [← lat_eq (by kettle [hx])]
    exact g.height age low _ (by eprice [])
  · rintro x ⟨⟨hx, h⟩, patch⟩
    exact ⟨hx, h.resolve_right (fun k => g.clear_patch age bill (x := x) (by kettle [hx]) hp k patch)⟩
  · intro x hx hz
    have h : Under (s 265) (- z x) :=
      (Under.priced (((Price.ofNat 6).mul (ExactPrice.mon (s 268)).price).mono (by eprice []))).down
        (by simpa only [neg_neg] using! neg_le_neg hz)
    exact ⟨⟨by kettle [hx], .inr h⟩, g.clear_patch age bill (by kettle [hx]) hp h⟩
  · intro j hj x hz alive
    obtain ⟨X, rfl, hX, f⟩ := g.live (d := false) alive
    have rank : X.rank ≤ 8 := by
      change X.role.rank.val ≤ 8 at hj
      unfold Token.rank; omega
    have wet : Wet e X (v, x) := ⟨false, .inl f⟩
    have gap_pos : 0 < gap H x := sub_pos.mpr (g.below (x := (v, x)) hX rank wet)
    have shell : srad x ∈ Set.Icc 2.99 3.01 := g.wet_shell (x := (v, x)) hX wet
    have twice : Under (s 269) (2 * (H).d ^ s 269) := by
      rw [two_mul]
      exact .priced ((g.stamp age _).price.add (g.stamp age _).price)
    kettle [gap_pos, hz, mon_pos (s 268), g.offset bill (x := x) (by kettle [shell]),
      Under.leiff.mp twice (s 268) (by eprice [])]
  · intro x h hx
    have z := g.offset bill (x := x) (by kettle [hx])
    unfold gap lookout at z
    kettle [z, g.wide_zone h, g.dust (s 270), g.finer (s 270) (s 271.7)]

end Purse

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet
