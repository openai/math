module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeRates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.RSiloSlipYear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DScopeSwoop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope.Zone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.DGeoMeasure
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

/-!
# Width in the annulus

Here we apply the ladder arithmetic to get strict margins between
diameters (H much wider than O, O a large **fixed** multiple of L,
L much wider than the lip, and the next year's H tier much narrower
than that). See `Weather.{Odiam_W,lipDiam_Ldiam}` and
`Slip.{W_Hdiam,next_Hdiam_a}`.

We use a width budget `width` cheaper (smaller) than any pen budget.

Depth zones have valuation width as long as the thresholds are not
too close to zero; their infinitesimal safety margins are relative.
We allow quite cheap widths. For example,
if the lower test `b` is at least one tenth of a millionth of even
*next* year's W, the zone `above` has room at today's `width`, which
is cheaper than any pen budget. See `Weather.room_wax_above`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

section
open ZoomCalc T.Glide D D.Geo

variable [Request] [Design] [Forecast] [Zoom]

namespace D.Scope

/-- Numeric footing for annular propagation. -/
structure Weather (a : Ann K) (s : Slip) : Prop where
  refined : Dial.Refined s.oldPage s.x s.dialPrices
  ann : a.Regular s.dialPrices.χ

abbrev width (s : Slip) : ℝ := s.x * c 70

theorem width_lt_pen (s : Slip) (i : Year.Cell) (n : ℕ) :
    width s < s.year.pen i n :=
  lt_of_lt_of_le (by eprice [s.pos]) (s.year.width_bounds (Year.penPage i) n).1

end D.Scope

variable {a : Ann K} {s : Slip}

local notation "p" => s.dialPrices
local notation "d" => s.dial

namespace Slip
open D.Scope
variable (s)

omit [Forecast] in
private theorem Hdiam_aux {d' : Dial K} (hd : 0 ≤ d'.W) : 1e40 * d'.W ≤ d'.Hdiam := by
  have h : (1e40 : ℝ) ≤ (c 42 : ℝ) / 2 := by eprice []
  have i := K.real_strictMono.monotone h
  rw [map_div₀, map_natCast, map_ofNat,
      show K.real 1e40 = (1e40 : K) by norm_num; rw [map_ofNat]] at i
  exact mul_le_mul_of_nonneg_right i hd

theorem W_Hdiam : 1e40 * (d).W ≤ (d).Hdiam := Hdiam_aux s.scale.W_pos.le
theorem next_W_Hdiam : 1e40 * s.nextDial.W ≤ s.nextDial.Hdiam := Hdiam_aux s.nextScale.W_pos.le

theorem nextW_price : s.nextDialPrices.W = 2 * (s.x * c 63) := rfl

theorem nextW_width :
    2 * s.nextDialPrices.W ≤ width s := by
  rw [s.nextW_price]
  eprice [s.pos]

theorem next_Hdiam_a :
    1e40 * s.nextDial.Hdiam ≤ (d).a := by
  have e : (p).a = s.x * 10 := rfl
  ezprice +sign [s.scale.a_pos, s.scale.a, s.nextScale.Hdiam, s.nextW_price, e, s.pos]

end Slip

namespace D.Scope.Weather

variable (h : Weather a s)

include h

theorem ladder : (p).Ladder := h.refined.toLadder

theorem Δ_le_W : (p).Δ ≤ (p).W := by
  linarith only [h.ladder.Δ_pos, h.ladder.Δ_pi, h.ladder.pi_W]

theorem W_le_δ : (p).W ≤ (p).δ := by
  linarith only [h.ladder.W_pos, h.ladder.W_δ]

theorem two_δ_le_a : 2 * (p).δ ≤ (p).a := by
  linarith only [h.ladder.δ_pos, h.ladder.δ_a]

theorem two_a_width : 2 * (p).a ≤ width s := by
  rw [h.refined.fine]
  eprice [s.pos]

theorem χ_le_Δ : (p).χ ≤ (p).Δ := by
  linarith only [h.ladder.χ_pos, h.ladder.χ_Δ]

theorem Odiam_W : 1e40 * (d).Odiam ≤ (d).W := by
  ezprice +sign [s.scale.Odiam, s.scale.W, s.scale.W_pos, h.W_le_δ, h.ladder.W_pos]

theorem lipDiam_Ldiam : 1e40 * (d).lipDiam ≤ (d).Ldiam := by
  ezprice +sign [s.scale.lipDiam, s.scale.Ldiam, s.scale.Ldiam_pos, h.ladder.δ_a, h.ladder.δ_pos]

theorem diam_le (k : Row) : k.diam d ≤ (d).Hdiam := by
  have w : (d).W ≤ (d).Hdiam := by
    linarith only [s.scale.W_pos, s.W_Hdiam]
  have o : (d).Odiam ≤ (d).W := by
    linarith only [s.scale.Odiam_pos, h.Odiam_W]
  have l : (d).Ldiam ≤ (d).Odiam :=
    mul_le_of_le_one_left s.scale.Odiam_pos.le (by norm_num)
  cases k
  · refine le_trans ?_ (l.trans (o.trans w))
    change (d).lipDiam ≤ _
    linarith only [s.scale.lipDiam_pos, h.lipDiam_Ldiam]
  · exact l.trans (o.trans w)
  · exact o.trans w
  · exact le_refl _

theorem band_depth :
    100 * (d).Hdiam ≤ a.a * a.quiet / 2 := by
  ezprice +sign [s.scale.Hdiam, h.ann.a.pos, h.ann.a.inv,
    h.ann.quiet.pos, h.ann.quiet.inv, h.ladder.χ_pos, h.ladder.χ_Δ, h.Δ_le_W]

theorem chord_high : High (p).Δ (10 * Row.high.ℓ d) := by
  change High _ (10 * K.sqrt (d).Hdiam)
  ezprice [s.scale.Hdiam, h.ladder.Δ_pi, h.ladder.pi_W, h.ladder.Δ_pos]

end D.Scope.Weather
end

/-! ## Zone widths -/

namespace D.Scope.Weather

open ZoomCalc DSL T.Glide

variable [Request] [Design] [Forecast] [Zoom]
  {a : Ann K} {s : Slip} (h : Weather a s)
  {u : ℝ} {b t j : K} {x y : K4}

local notation "p" => s.dialPrices
local notation "d" => s.dial

include h

private theorem gap (hu : 2 * (p).Δ ≤ u) : u / 2 + (p).χ ≤ u := by
  linarith only [hu, h.χ_le_Δ]

theorem level_high (hu : 2 * (p).Δ ≤ u) (k : High u (x - y)) :
    High (u / 2) (a.level x - a.level y) :=
  Door.high_level h.ann (k.mono (h.gap hu))

theorem room_above (hu : 2 * (p).Δ ≤ u) (hb : Low (u / 2) b) :
    Room u (above a b) :=
  fun _ hx _ e => Fuzzy.perturb_right hx hb (h.level_high hu e)

theorem room_below (hu : 2 * (p).Δ ≤ u) (ht : Low (u / 2) t) :
    Room u (below a t) :=
  fun _ hx _ e => Fuzzy.perturb hx ht (h.level_high hu e)

theorem room_strip (hu : 2 * (p).Δ ≤ u) (hb : Low (u / 2) b) (ht : Low (u / 2) t) :
    Room u (strip a b t) :=
  (h.room_above hu hb).inter (h.room_below hu ht)

theorem strip_tube (lo : -3 * (d).Hdiam ≤ b) (hi : t ≤ 3 * (d).Hdiam) :
    strip a b t ⊆ a.tube := by
  rintro x ⟨bot, top⟩
  have pos := s.scale.Hdiam_pos
  have lower := (Fuzzy.trans_left bot lo).neg.two_mul (by linarith only [pos])
  have upper := (Fuzzy.trans_right top hi).two_mul (by linarith only [pos])
  apply Door.tube h.ann
  apply le_trans _ h.band_depth
  exact abs_le.mpr ⟨by linarith only [lower, pos], by linarith only [upper, pos]⟩

theorem admit_perturb (hu : 2 * (p).Δ ≤ u)
    (hy : (d).Admit a j y) (hx : x ∈ a.tube) (near : High u (x - y)) :
    (d).Admit a j x :=
  hy.perturb h.ann (by linarith only [hu, h.ladder.Δ_pos]) s.scale.Δ_pos.le
    (s.scale.Δ.low.mono (by linarith only [hu])) (near.mono (h.gap hu)) hx

theorem room_shady (hu : 2 * (p).Δ ≤ u) (hb : Low (u / 2) b) (ht : Low (u / 2) t)
    (lo : -3 * (d).Hdiam ≤ b) (hi : t ≤ 3 * (d).Hdiam) :
    Room u (shady a d b t j) := by
  rintro x ⟨hx, out⟩ y e
  refine ⟨h.room_strip hu hb ht _ hx e, fun hy => out ?_⟩
  exact h.admit_perturb hu hy (h.strip_tube lo hi hx)
    (by rw [← neg_sub]; exact High.neg e)

theorem door_fee : 2 * (p).Δ ≤ 4 * (p).δ := by
  linarith only [h.Δ_le_W, h.W_le_δ, h.ladder.δ_pos]

omit h in
theorem door_low (hu : 4 * (p).δ ≤ u) :
    Low (u / 2) (2 * (d).Ldiam) := by
  ezprice [s.scale.Ldiam, hu]

theorem room_door (hu : 4 * (p).δ ≤ u) (hb : Low (u / 2) b) :
    Room u ((d).door a b) :=
  h.room_strip (h.door_fee.trans hu) hb (door_low hu)

theorem room_outer (hu : 4 * (p).δ ≤ u) (hb : Low (u / 2) b) (lo : -3 * (d).Hdiam ≤ b) :
    Room u (outer a d b) := by
  apply h.room_shady (h.door_fee.trans hu) hb (door_low hu) lo
  have : (d).Ldiam ≤ (d).Hdiam := h.diam_le .low
  linarith only [this, s.scale.Hdiam_pos]

theorem width_fee : 4 * (p).δ ≤ width s := by
  linarith only [h.two_δ_le_a, h.two_a_width]

theorem width_fee' : 2 * (p).Δ ≤ width s := h.door_fee.trans h.width_fee

omit h in
theorem cheap_low (hu : 2 * (p).a ≤ u) (hb : Fuzzy (d).a b) :
    Low (u / 2) b :=
  hb.low s.scale.a_pos.le (s.scale.a.low.mono (by linarith only [hu]))

theorem width_low (hb : Fuzzy (d).a b) : Low (width s / 2) b :=
  cheap_low h.two_a_width hb

/-! ## Wax zones -/

local notation "wax" => 0.10e-6 * s.nextDial.W

omit h in
theorem wax_pos : 0 < wax :=
  mul_pos (by norm_num) s.nextScale.W_pos

omit h in
theorem wax_low (hb : Fuzzy wax b) : Low (width s / 2) b := by
  apply hb.low (wax_pos (s := s)).le
  ezprice [s.nextW_width, s.nextScale.W]

theorem room_wax_above (hb : Fuzzy wax b) : Room (width s) (above a b) :=
  h.room_above h.width_fee' (wax_low hb)

theorem room_wax_door (hb : Fuzzy wax b) : Room (width s) ((d).door a b) :=
  h.room_door h.width_fee (wax_low hb)

theorem room_wax_outer (hb : Fuzzy wax b) : Room (width s) (outer a d b) :=
  h.room_outer h.width_fee (wax_low hb)
    (by linarith only [s.scale.Hdiam_pos, hb.pos (wax_pos (s := s))])

omit h in
theorem wax_le_a : wax ≤ (d).a := by
  linarith only [s.next_Hdiam_a, s.next_W_Hdiam, s.nextScale.W_pos]

end D.Scope.Weather

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
