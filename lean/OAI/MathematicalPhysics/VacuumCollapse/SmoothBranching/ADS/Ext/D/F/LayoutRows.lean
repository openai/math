module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.LayoutCounters
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.FareDoor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DPrice

/-!
# Separation and cuts at the stations

Half-belts, outlet, halos and cuts in a kiosk, from the spacing
certificate. These ensure the local meeting rules apply on their
proper sides.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide J RoadRates
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

/-! ## Ordering at cuts -/

section
omit [Request] [Design] [Forecast]

/-- The (non-strict) order allowing a cut-width error. -/
def Below (p : ℝ) (x y : K) : Prop := x ≤ y ∨ Price p (x - y)

namespace Below
variable {p q : ℝ} {x y z : K}

theorem refl : Below p x x := .inl le_rfl

theorem mono (h : Below p x y) (g : q ≤ p) : Below q x y :=
  h.imp_right (·.mono g)

theorem smaller (h : Below p x y) (g : z ≤ x) : Below p z y := by
  rcases le_total z y with hy | hy
  · exact .inl hy
  rcases h with hx | hx
  · exact .inl (g.trans hx)
  · exact .inr (hx.of_le (sub_nonneg.mpr hy) (sub_le_sub_right g y))

theorem neg (h : Below p x y) : Below p (-y) (-x) := by
  simpa only [Below, neg_le_neg_iff, neg_sub_neg] using h

theorem larger (h : Below p x y) (g : y ≤ z) : Below p x z := by
  simpa only [neg_neg] using (h.neg.smaller (neg_le_neg g)).neg

theorem trans (h : Below p x y) (k : Below p y z) : Below p x z := by
  rcases k with hy | hy
  · exact h.larger hy
  rcases h with hx | hx
  · exact smaller (.inr hy) hx
  · exact .inr (hx.sub_trans hy)

theorem both (h : Below p x y) (k : Below p y x) : Price p (x - y) := by
  rcases h with h | h
  · rcases k with k | k
    · rw [h.antisymm k, sub_self]
      exact .zero
    · exact k.sub_symm
  exact h

theorem total : Below p x y ∨ Below p y x :=
  (le_total x y).imp Or.inl Or.inl

theorem of_not (h : ¬ Below p y x) : Below p x y :=
  total.resolve_right h

theorem lt (h : ¬ Below p y x) : x < y := not_le.mp fun he => h (.inl he)

theorem far (h : x ≤ y) (g : ¬ Price p (y - x)) : ¬ Below p y x :=
  fun hx => g (hx.both (.inl h))

theorem low (h : x ≤ y) (g : Low q (y - x)) (hq : q < p) : ¬ Below p y x :=
  far h (fun hx => not_le_of_gt hq (hx.le g))

theorem apart (h : Below p x y) (g : ¬ Below p z y) : ¬ Below p z x :=
  fun hz => g (hz.trans h)

theorem apart' (h : Below p x y) (g : ¬ Below p x z) : ¬ Below p y z :=
  fun hz => g (h.trans hz)

end Below
end

namespace Chance
variable {c : Chance} {x y z : K} {s : HalfBelt}

theorem wire_iff : c.InHalf x .wire y ↔ Below c.gapRate x y :=
  or_congr_right' fun _ => ⟨fun h => Price.sub_symm h, fun h => Price.sub_symm h⟩

theorem gate_iff : c.InHalf x .gate y ↔ Below c.gapRate y x := Iff.rfl

theorem Gap.refl : c.Gap x x := by unfold Gap; rw [sub_self]; exact .zero

theorem Gap.symm (h : c.Gap x y) : c.Gap y x := Price.sub_symm h

theorem Gap.trans (h : c.Gap x y) (g : c.Gap y z) : c.Gap x z := Price.sub_trans g h

theorem Gap.inHalf (h : c.Gap x y) : c.InHalf x s y := by
  cases s <;> exact .inr h

theorem InHalf.refl : c.InHalf x s x := Gap.refl.inHalf

theorem InHalf.trans (h : c.InHalf x s y) (g : c.InHalf y s z) : c.InHalf x s z := by
  cases s
  · exact wire_iff.mpr ((wire_iff.mp h).trans (wire_iff.mp g))
  · exact Below.trans g h

theorem InHalf.total : c.InHalf x .wire y ∨ c.InHalf x .gate y :=
  (le_total x y).imp Or.inl Or.inl

theorem InHalf.gap (h : c.InHalf x .wire y) (g : c.InHalf x .gate y) :
    c.Gap x y := Below.both g (wire_iff.mp h)

/-! ## Width relations through the center of the belt -/

/-- Enough room for the spacing and cut arguments.
`annFee` will actually be much smaller. -/
def Room (c : Chance) : Prop :=
  -(c.ω * 1e-12) ≤ c.annFee ∧ c.annFee ≤ c.ω * 1e-12

theorem threshold_outlet (c : Chance) : c.threshold < c.outletRate := by
  eprice [c.y.pos]

theorem outlet_spread (c : Chance) : c.outletRate < c.spreadRate := by
  eprice [c.y.pos]

theorem spread_gap (c : Chance) : c.spreadRate < c.gapRate := by
  eprice [c.y.pos]

theorem beam_gap (c : Chance) : c.beamWidth < c.gapRate := by
  eprice [c.y.pos]

namespace Room
variable (r : c.Room)
include r

theorem spread_halo : c.spreadRate < c.haloWidth := by
  eprice [r.1, c.y.pos]

theorem halo_beam : c.haloWidth < c.beamWidth := by
  eprice [r.2, c.y.pos]

theorem halo_gap : c.haloWidth < c.gapRate :=
  r.halo_beam.trans c.beam_gap

theorem beam_lo : c.beamWidth < c.loWidth := by
  eprice [r.1, c.y.pos]

theorem lo_gap : c.loWidth < c.gapRate := by
  eprice [r.2, c.y.pos]

theorem gap_glow : c.gapRate < c.glowWidth := by
  eprice [r.1, c.y.pos]

end Room

theorem glow_hi (c : Chance) : c.glowWidth < c.hiWidth := by
  eprice [c.y.pos]

theorem threshold_spread (c : Chance) : c.threshold < c.spreadRate :=
  c.threshold_outlet.trans c.outlet_spread

theorem slope_threshold (c : Chance) : 2 * c.dWidth < c.threshold := by
  eprice [c.y.pos]

variable (c)

theorem turn_exact (x y) :
    ExactPrice (c.turnPrice x y) (max c.dSlope (x - y).sqrt) :=
  RoadRates.exact_price ((mon_pos _).trans_le (le_max_left _ _)).ne'

theorem le_turn_iff (p : ℝ) :
    p ≤ c.turnPrice x y ↔ p ≤ c.dWidth ∧ Below (2 * p) x y := by
  rw [← (c.turn_exact x y).price_iff, ← price_mon_iff]
  constructor
  · intro h
    refine ⟨h.of_le (mon_pos _).le (le_max_left _ _), ?_⟩
    rcases le_total x y with hxy | hyx
    · exact .inl hxy
    have ht := (h.of_le (K.sqrt_nonneg _) (le_max_right _ _)).pow 2
    rw [K.sq_sqrt (sub_nonneg.mpr hyx)] at ht
    norm_cast at ht
    exact .inr ht
  · rintro ⟨h, hb⟩
    rcases max_choice c.dSlope (x-y).sqrt with e|e <;> rw [e]
    · exact h
    rcases hb with hle | hp
    · rw [K.sqrt_nonpos (sub_nonpos.mpr hle)]
      exact .zero
    · simpa only [mul_div_cancel_left₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using hp.sqrt

theorem turn_le (x y) : c.turnPrice x y ≤ c.dWidth :=
  ((c.le_turn_iff _).mp le_rfl).1

theorem turn_mono (x) (h : Below (2 * c.dWidth) y z) :
    c.turnPrice x y ≤ c.turnPrice x z := by
  obtain ⟨hd, hy⟩ := (c.le_turn_iff _).mp (le_refl (c.turnPrice x y))
  exact (c.le_turn_iff _).mpr
    ⟨hd, hy.trans (h.mono (mul_le_mul_of_nonneg_left hd zero_le_two))⟩

theorem yCore_le (x y) : c.yCore ≤ c.yWidth x y :=
  le_sub_iff_add_le.mpr (add_le_add le_rfl (c.turn_le x y))

variable {c}

theorem yWidth_eq (h : Below c.threshold x y) :
    c.yWidth x y = c.yCore := by
  have e := (c.turn_le x y).antisymm
    ((c.le_turn_iff _).mpr ⟨le_rfl, h.mono c.slope_threshold.le⟩)
  rw [yWidth, e, loWidth, add_sub_cancel_right]

theorem Transverse.trans (h : c.Transverse x y) (g : c.Transverse y z) :
    c.Transverse x z :=
  Below.trans g h

theorem Transverse.glow (h : c.Transverse x y) :
    c.normalWidth x .glow y = c.glowWidth := by
  rw [normalWidth, ite_eq_left h]

theorem Transverse.regular (h : c.Transverse x y) :
    c.normalWidth x .regular y = c.hiWidth := by
  rw [normalWidth, ite_eq_left h]

theorem normal_tangent (w : GaugeWidth) (h : ¬ c.Transverse x y) :
    c.normalWidth x w y = c.loWidth := by
  unfold normalWidth
  rw [ite_eq_right h]

theorem normal_widths (c : Chance) (x y) :
    c.normalWidth x .glow y ≤ c.normalWidth x .regular y := by
  unfold normalWidth
  split_ifs
  · exact c.glow_hi.le
  · exact le_rfl

theorem Transverse.le (h : c.Transverse x y) (w : GaugeWidth) :
    c.glowWidth ≤ c.normalWidth x w y := by
  cases w
  · rw [h.regular]
    exact c.glow_hi.le
  · rw [h.glow]

theorem Room.normal_ge (r : c.Room) (x w y) :
    c.loWidth ≤ c.normalWidth x w y := by
  by_cases h : c.Transverse x y
  · exact (r.lo_gap.trans r.gap_glow).le.trans (h.le w)
  · rw [normal_tangent w h]

theorem Room.normal_le (r : c.Room) (x w y) :
    c.normalWidth x w y ≤ c.hiWidth := by
  unfold normalWidth
  split_ifs
  · cases w
    · exact le_rfl
    · exact c.glow_hi.le
  · exact ((r.lo_gap.trans r.gap_glow).trans c.glow_hi).le

theorem yWidth_stable (x) (h : Price c.threshold (z - y)) :
    c.yWidth x z = c.yWidth x y := by
  have hp := h.mono c.slope_threshold.le
  have e := (c.turn_mono x (.inr hp)).antisymm (c.turn_mono x (.inr hp.sub_symm))
  rw [yWidth, e]

theorem normal_stable (x w) (h : Price c.threshold (z - y)) :
    c.normalWidth x w z = c.normalWidth x w y := by
  unfold normalWidth
  have e : c.Transverse x z ↔ c.Transverse x y :=
    ⟨fun t => t.trans (.inr h.sub_symm), fun t => t.trans (.inr h)⟩
  classical
  exact if_congr e rfl rfl

theorem Halo.refl : c.Halo x x := by
  rw [Halo, sub_self]; exact .zero

theorem Halo.symm (h : c.Halo x y) : c.Halo y x := Price.sub_symm h

theorem Halo.trans (h : c.Halo x y) (g : c.Halo y z) : c.Halo x z :=
  Price.sub_trans g h

theorem Seal.row (h : c.Seal x y) : Price c.beamWidth (y - x) := by
  unfold Seal Gap at h
  refine (h.mono c.beam_gap.le).sub_trans ?_
  rw [add_sub_cancel_left]
  exact .mon _

theorem Seal.not_gate (h : c.Seal x y) : ¬ c.InHalf x .gate y := by
  intro g
  have g' := Below.trans (.inr (Price.sub_symm h)) g
  refine Below.low ((le_add_of_nonneg_right (mon_pos _).le)) ?_ c.beam_gap g'
  rw [add_sub_cancel_left]
  exact (ExactPrice.mon _).low

theorem Seal.wire (h : c.Seal x y) : c.InHalf x .wire y :=
  InHalf.total.resolve_right h.not_gate

theorem Seal.not_gap (h : c.Seal x y) : ¬ c.Gap x y :=
  fun g => h.not_gate g.inHalf

namespace Room
variable (r : c.Room)
include r

theorem threshold_halo : c.threshold < c.haloWidth :=
  c.threshold_spread.trans r.spread_halo

theorem halo_lo : c.haloWidth < c.loWidth :=
  r.halo_beam.trans r.beam_lo

theorem lo_threshold : c.threshold < c.loWidth :=
  r.threshold_halo.trans r.halo_lo

theorem beam_halo (h : Price c.beamWidth (y - x)) : c.Halo x y :=
  h.mono r.halo_beam.le

theorem seal_halo (h : c.Seal x y) : c.Halo x y :=
  r.beam_halo h.row

theorem gap_halo (h : c.Gap x y) : c.Halo x y :=
  Price.mono h r.halo_gap.le

theorem halo_threshold (h : c.Halo x y) : Price c.threshold (y - x) :=
  Price.mono h r.threshold_halo.le

theorem halo_transverse (t : c.Transverse x y) (h : c.Halo y z) : c.Transverse x z :=
  t.trans (.inr (r.halo_threshold h))

end Room

/-! ## Probe stability -/

/-- A radial step by at most the local probe width (ignoring floor). -/
def Radial (c : Chance) (a : K) (w : GaugeWidth) (x y : K) : Prop :=
  Price (c.normalWidth a w x) (y - x)

namespace Radial
variable {a : K} {w : GaugeWidth}

theorem refl : c.Radial a w x x := by
  rw [Radial, sub_self]; exact .zero

variable (r : c.Room) (h : c.Radial a w x y)
include r h

theorem lo : Price c.loWidth (y - x) := Price.mono h (r.normal_ge ..)

theorem halo : c.Halo x y := (h.lo r).mono r.halo_lo.le

theorem normal_eq (v) : c.normalWidth a v y = c.normalWidth a v x :=
  normal_stable _ _ (r.halo_threshold (h.halo r))

theorem y_eq : c.yWidth a y = c.yWidth a x :=
  yWidth_stable _ (r.halo_threshold (h.halo r))

theorem symm : c.Radial a w y x := by
  rw [Radial, h.normal_eq r]; exact Price.sub_symm h

theorem trans (k : c.Radial a w y z) : c.Radial a w x z := by
  rw [Radial, h.normal_eq r] at k
  exact k.sub_trans h

theorem gap (t : c.Transverse a x) : c.Gap x y :=
  Price.mono h (r.gap_glow.le.trans (t.le w))

theorem gap_move (t : c.Transverse a z) (g : c.Gap z x) :
    c.Gap z y :=
  g.trans (h.gap r (r.halo_transverse t (r.gap_halo g)))

theorem seal_move (t : c.Transverse a z) (s : c.Seal z x) :
    c.Seal z y :=
  Gap.trans s (h.gap r (r.halo_transverse t (r.seal_halo s)))

private theorem local_half (t : c.Transverse a z) (g : c.InHalf z s x)
    (g' : c.InHalf y s z) : c.InHalf z s y := by
  have hx : Price c.threshold (x - z) := by
    have hs : c.threshold ≤ c.gapRate := (c.threshold_spread.trans c.spread_gap).le
    have hy := r.halo_threshold (h.halo r)
    cases s
    · exact (Below.trans (.inr hy.sub_symm) ((wire_iff.mp g').mono hs)).both
        ((wire_iff.mp g).mono hs)
    · exact (Below.mono g hs).both ((Below.mono g' hs).trans (.inr hy))
  exact g.trans (h.gap r (t.trans (.inr hx))).inHalf

theorem inHalf (t : c.Transverse a z) (g : c.InHalf z s x) : c.InHalf z s y := by
  by_contra hn
  refine hn (h.local_half r t g ?_)
  cases s
  · exact wire_iff.mpr (Below.of_not (wire_iff.not.mp hn))
  · exact Below.of_not hn

end Radial

/-! ## Stability through the bed -/

theorem Bed.interval (hx : c.Bed x) (hz : c.Bed z)
    (hxy : Fuzzy x y) (hyz : Fuzzy y z) : c.Bed y :=
  ⟨Fuzzy.trans hx.1 hxy, hyz.trans hz.2⟩

theorem bed_price_lo (c : Chance) :
    ExactPrice (c.ω * 0.270) (-1e-8 * c.boxEnd) := by
  ezprice [c.y.pos]

theorem front_price_lo (c : Chance) :
    ExactPrice (c.ω * 0.270) (-0.5e-8 * c.boxEnd) := by
  ezprice [c.y.pos]

theorem Bed.price (h : c.Bed x) : Price (c.ω * 0.270) x := by
  rcases le_total 0 x with hx | hx
  · exact Fuzzy.price h.2 hx ((Price.mon _).mono (by eprice [c.y.pos]))
  · exact price_neg_iff.mp
      ((Fuzzy.neg h.1).price (neg_nonneg.mpr hx) c.bed_price_lo.price.neg)

theorem Bed.step (h : c.Bed x) (hy : High (c.ω * 0.272) (y - x)) : c.Bed y :=
  ⟨Fuzzy.perturb_right h.1 c.bed_price_lo.low (hy.mono (by eprice [c.y.pos])),
   Fuzzy.perturb h.2 (ExactPrice.mon _).low hy⟩

theorem FrontRow.step (h : c.FrontRow x) (hy : High (c.ω * 0.270) (y - x)) :
    c.FrontRow y :=
  Fuzzy.perturb_right h c.front_price_lo.low hy

theorem FrontRow.bed (h : c.FrontRow x) (hx : x ≤ c.bedTop) : c.Bed x := by
  refine ⟨Fuzzy.trans_left h ?_, Fuzzy.of_le hx⟩
  exact mul_le_mul_of_nonneg_right (by norm_num) (mon_pos _).le

theorem front_zero (c : Chance) : c.FrontRow 0 :=
  Fuzzy.of_le (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (mon_pos _).le)

theorem bed_zero (c : Chance) : c.Bed 0 :=
  c.front_zero.bed (mon_pos _).le

theorem Radial.bed {a w} (r : c.Room) (h : c.Radial a w x y) (b : c.Bed x) :
    c.Bed y :=
  b.step ((r.halo_threshold (h.halo r)).high (by eprice [c.y.pos]))

theorem Radial.front {a w} (r : c.Room) (h : c.Radial a w x y) (b : c.FrontRow x) :
    c.FrontRow y :=
  b.step ((r.halo_threshold (h.halo r)).high (by eprice [c.y.pos]))

theorem Radial.range {a w} (r : c.Room) (h : c.Radial a w x y) (b : fog z x)
    (hz : Low (c.ω * 0.3) z) : fog z y :=
  Fuzzy.perturb_right b hz ((r.halo_threshold (h.halo r)).high (by eprice [c.y.pos]))

theorem turn_bed (hx : c.Bed x) (hy : c.Bed y) :
    c.ω * 0.135 ≤ c.turnPrice x y :=
  (c.le_turn_iff _).mpr ⟨by eprice [c.y.pos],
    .inr ((hx.price.sub hy.price).mono (by eprice [c.y.pos]))⟩

end Chance

/-! ## Outlet geometry -/

namespace Road
variable {r : Road} {x y : K} {s : HalfBelt} {w : GaugeWidth}

theorem outlet_offset (r : Road) : r.center - r.outlet = mon r.c.outletRate :=
  sub_sub_cancel _ _

theorem outlet_near (r : Road) : Price r.c.threshold (r.outlet - r.center) :=
  Price.sub_symm (by rw [r.outlet_offset]; exact (Price.mon _).mono r.c.threshold_outlet.le)

theorem outlet_transverse (r : Road) : r.c.Transverse r.center r.outlet :=
  .inr r.outlet_near

theorem outlet_separation (r : Road) :
    ¬ Below r.c.spreadRate r.center r.outlet :=
  Below.low (sub_le_self _ (mon_pos _).le)
    (show Low r.c.outletRate (r.center - r.outlet) by
      rw [r.outlet_offset]
      exact (ExactPrice.mon _).low)
    r.c.outlet_spread

/-- Separation by more than a gap-width. -/
theorem split (r : Road)
    (hx : Below r.c.spreadRate r.center x) (hy : Below r.c.spreadRate y r.outlet) :
    ¬ r.c.InHalf y .gate x := fun h =>
  r.outlet_separation (hx.trans ((Below.mono h r.c.spread_gap.le).trans hy))

theorem not_quiet (r : Road) (hx : Below r.c.spreadRate r.center x) :
    ¬ r.Quiet x :=
  r.split hx Below.refl

theorem Quiet.not_wire (h : r.Quiet x) : ¬ r.InHalf .wire x :=
  fun g => r.not_quiet ((Chance.wire_iff.mp g).mono r.c.spread_gap.le) h

theorem Quiet.gate (h : r.Quiet x) : r.InHalf .gate x :=
  Chance.InHalf.total.resolve_left h.not_wire

theorem Quiet.transverse (h : r.Quiet x) : r.c.Transverse r.center x :=
  (Below.mono h.gate (r.c.threshold_spread.trans r.c.spread_gap).le)

theorem seal_not_wire (h : r.c.Seal r.outlet x) : ¬ r.InHalf .wire x := by
  have hx : Below r.c.spreadRate x r.outlet := .inr (h.row.mono (by eprice [r.c.y.pos]))
  exact fun g => r.outlet_separation (((Chance.wire_iff.mp g).mono r.c.spread_gap.le).trans hx)

/-! ### Probe invariance of paying -/

theorem InHalf.move (room : r.c.Room) (rad : r.c.Radial r.center w x y)
    (h : r.InHalf s x) : r.InHalf s y :=
  rad.inHalf room (.inl le_rfl) h

theorem Quiet.move (room : r.c.Room) (rad : r.c.Radial r.center w x y)
    (h : r.Quiet x) : r.Quiet y :=
  rad.inHalf room r.outlet_transverse h

variable {ℓ : r.r.Label} {e b k : ℕ}

theorem Dorm.move (room : r.c.Room) (rad : r.c.Radial r.center w x y)
    (h : r.Dorm ℓ x) : r.Dorm ℓ y where
  mid g := h.mid (g.move room (rad.symm room))
  out g := h.out (g.move room (rad.symm room))

theorem Pays.move (room : r.c.Room) (rad : r.c.Radial r.center w x y)
    (h : r.Pays e b k ℓ x) : r.Pays e b k ℓ y where
  toDorm := h.toDorm.move room rad
  letters := h.letters
  load g := h.load (g.move room (rad.symm room))
  gap g := h.gap ((rad.symm room).gap_move room (.inl le_rfl) g)

end Road

/-! ## Central depths, cuts and halos -/

namespace Kiosk

/-- In the central band through and slightly past both cuts. -/
def Middle (k : Kiosk) (x : K) : Prop :=
  Price k.c.threshold (x - k.center)

namespace Middle
open scoped DPrice
variable {k : Kiosk} {x y : K}

theorem center (k : Kiosk) : k.Middle k.center :=
  show Price _ _ by rw [sub_self]; exact .zero

theorem transverse (h : k.Middle x) : k.c.Transverse k.center x := .inr h

theorem yWidth (h : k.Middle x) : k.c.yWidth k.center x = k.c.yCore :=
  Chance.yWidth_eq (.inr (Price.sub_symm h))

theorem step (h : k.Middle x) (g : Price k.c.threshold (y - x)) : k.Middle y :=
  g.sub_trans h

theorem gap (h : k.Middle x) (g : k.c.Gap x y) : k.Middle y :=
  h.step (Price.mono g (k.c.threshold_spread.trans k.c.spread_gap).le)

theorem of_seal (h : k.Middle x) (g : k.c.Seal x y) : k.Middle y :=
  h.step (g.row.mono (by eprice [k.c.y.pos]))

theorem halo (r : k.c.Room) (h : k.Middle x) (g : k.c.Halo x y) : k.Middle y :=
  h.step (r.halo_threshold g)

theorem exactPrice (h : k.Middle x) : ExactPrice (k.c.ω * 0.275) x := by
  unfold Middle at h
  dprice k.c.y.pos [h]

theorem front (h : k.Middle x) : k.c.FrontRow x :=
  k.c.front_zero.step (by rw [sub_zero]; dprice k.c.y.pos [h.exactPrice])

theorem bed (h : k.Middle x) : k.c.Bed x :=
  k.c.bed_zero.step (by rw [sub_zero]; dprice k.c.y.pos [h.exactPrice])

theorem lower (h : k.Middle x) : k.center / 2 < x := by
  unfold Middle at h
  have high : High (k.c.ω * 0.275) (k.center - x) := by dprice k.c.y.pos [h]
  have lo : Low (k.c.ω * 0.275) (k.center / 2) := by dprice k.c.y.pos []
  have hh := high.abs_lt lo
  rw [abs_of_pos (half_pos (mon_pos _))] at hh
  have hh' : k.center - x < k.center / 2 := (abs_lt.mp hh).2
  rwa [sub_lt_comm, sub_half] at hh'

theorem pos (h : k.Middle x) : 0 < x := (half_pos (mon_pos _)).trans h.lower

theorem range (h : k.Middle x) : Chance.fog (k.center / 2) x :=
  Fuzzy.of_le h.lower.le

theorem bounds (h : k.Middle x) :
    x ∈ Set.Icc (mon (k.c.ω * 0.27505)) (mon (k.c.ω * 0.27495)) := by
  rw [← abs_of_pos h.pos]
  exact ⟨(h.exactPrice.low.mon_lt_abs (by eprice [k.c.y.pos])).le,
    (h.exactPrice.price.high (by eprice [k.c.y.pos])).abs_lt_mon.le⟩

end Middle

namespace Good
variable {k : Kiosk} {H} {x y : K} {s t : k.Stop}
variable (g : k.Good H)
include g

theorem spread_slot (s) : Price k.c.spreadRate (k.xSlot s - k.center) :=
  (g.spread s).mono (by eprice [k.c.y.pos])

theorem middle (s) : k.Middle (k.xSlot s) :=
  (g.spread_slot s).mono k.c.threshold_spread.le

variable (r : k.c.Room)
include r

theorem halo_spread (h : k.c.Halo (k.xSlot s) x) :
    Price k.c.spreadRate (x - k.center) :=
  (Price.mono h r.spread_halo.le).sub_trans (g.spread_slot s)

theorem halo_middle (h : k.c.Halo (k.xSlot s) x) : k.Middle x :=
  (g.middle s).halo r h

theorem halo_gap (s) : ¬ k.c.Halo k.center (k.xSlot s) := by
  intro h
  exact not_le_of_gt (show _ < k.c.haloWidth by eprice [k.c.y.pos, r.1])
    (Price.le h (g.gap s))

theorem halo_unique (h : k.c.Halo (k.xSlot s) x) (j : k.c.Halo (k.xSlot t) x) : s = t := by
  by_contra e
  exact not_le_of_gt (show _ < k.c.haloWidth by eprice [k.c.y.pos, r.1])
    (Price.le (j.trans h.symm) (g.spacing e))

theorem halo_center (h : k.c.Halo (k.xSlot s) x) : ¬ k.c.Halo k.center x :=
  fun hc => g.halo_gap r s (hc.trans h.symm)

theorem halo_no_gap (h : k.c.Halo (k.xSlot s) x) : ¬ k.c.Gap k.center x :=
  fun hc => g.halo_center r h (r.gap_halo hc)

theorem halo_no_seal (h : k.c.Halo (k.xSlot s) x) : ¬ k.c.Seal k.center x :=
  fun hc => g.halo_center r h (r.seal_halo hc)

theorem halo_wire (h : k.c.Halo (k.xSlot s) x) (w : k.side s = .wire) :
    k.center < x := by
  apply Below.lt (p := k.c.haloWidth)
  intro hx
  exact g.halo_gap r s (Below.both (Below.trans (.inr h.symm) hx) (.inl (g.wire w).le))

theorem halo_gate (h : k.c.Halo (k.xSlot s) x) (w : k.side s = .gate) :
    x < k.center := by
  apply Below.lt (p := k.c.haloWidth)
  intro hx
  exact g.halo_gap r s (Below.both (.inl (g.gate w).le) (hx.trans (.inr h)))

theorem halo_side (h : k.c.Halo (k.xSlot s) x) : k.c.InHalf k.center (k.side s) x := by
  cases w : k.side s
  · exact .inl (g.halo_wire r h w).le
  · exact .inl (g.halo_gate r h w).le

theorem halo_half (h : k.c.Halo (k.xSlot s) x) {v} :
    k.c.InHalf k.center v x ↔ k.side s = v := by
  constructor
  · intro hv
    have hs := g.halo_side r h
    generalize k.side s = a at hs ⊢
    cases a <;> cases v
    · rfl
    · exact (g.halo_no_gap r h (hs.gap hv)).elim
    · exact (g.halo_no_gap r h (hv.gap hs)).elim
    · rfl
  · rintro rfl
    exact g.halo_side r h

theorem halo_finite (x) : {j : k.Glider | k.c.Halo (k.xSlot j.1) x}.Finite :=
  Set.Finite.of_injOn (f := Prod.snd) (fun _ _ => Set.mem_univ _)
    (fun _ hi _ hj e => Prod.ext (g.halo_unique r hi hj) e) (Set.finite_univ)

end Good
end Kiosk

namespace Gateway
variable {f : Gateway} {x y : K} {s : f.Stop}

theorem outlet_middle (f : Gateway) : f.Middle f.road.outlet :=
  f.road.outlet_near

variable (g : f.Good 0) (r : f.c.Room)
include g r

theorem halo_not_quiet (h : f.c.Halo (f.xSlot s) x) : ¬ f.road.Quiet x :=
  f.road.not_quiet (.inr (g.halo_spread r h).sub_symm)

theorem halo_no_outlet_seal (h : f.c.Halo (f.xSlot s) x) : ¬ f.c.Seal f.road.outlet x := by
  intro hx
  apply f.road.outlet_separation
  exact .inr ((g.halo_spread r h).sub_symm.sub_trans (Price.mono (r.seal_halo hx) r.spread_halo.le))

variable {τ : f.Txn} {n : ℕ}

theorem clears_of_halo (h : f.c.Halo (f.xSlot (f.stop τ)) x)
    (tube : ∀ i, (f.arrow (τ, i)).tube n (x, y)) :
    f.road.Clears n τ x y where
  tube := tube
  halo {j} hj := by
    change f.c.Halo (f.xSlot j.1) x
    rwa [f.coin_stop hj]
  out hx := (halo_not_quiet g r h hx).elim
  gap hx := (g.halo_no_gap r h hx).elim
  neutral {s} hx := by
    rcases τ with i | a
    · exact f.load_inl _ _
    have hh : f.half (f.target a.1) = s :=
      (g.port_side _).symm.trans ((g.halo_half r h).mp hx)
    rw [← hh]
    exact f.load_inr _
  mid hx i hi := by
    rcases τ with j | a
    · exact (hi rfl).elim
    rw [(f.coupon_ne a _).mp hi]
    have hh : f.half (f.target a.1) = .gate :=
      (g.port_side _).symm.trans ((g.halo_half r h).mp hx)
    change f.pay.internal (f.carrier (f.target a.1))
    generalize f.target a.1 = t at *
    rcases t with j | t
    · cases hh
    · trivial

end Gateway

/-! ## Stability of road widths -/

namespace Road

open Spool
variable {r : Road} {w : GaugeWidth} {x y : K × K} {a b : Place}

theorem cell_self : x ∈ r.cellXY w x := ⟨mem_disc_self, mem_disc_self⟩

theorem cell_radial (h : y ∈ r.cellXY w x) : r.c.Radial r.center w x.1 y.1 :=
  (mem_disc.mp h.1).price

theorem cell_anti : r.cellXY .regular x ⊆ r.cellXY .glow x :=
  fun _ h => ⟨disc_anti (r.c.normal_widths ..) h.1, h.2⟩

theorem cell_eq (room : r.c.Room) (h : y ∈ r.cellXY w x) :
    r.cellXY w y = r.cellXY w x := by
  have hr := cell_radial h
  rw [cellXY, cellXY, hr.normal_eq room, hr.y_eq room, disc_eq h.1, disc_eq h.2]

theorem hood_eq_prod (r : Road) (w : GaugeWidth) (a : Place) :
    r.hood w a = disc r.c.η a.1 ×ˢ r.cellXY w a.2 := rfl

theorem hood_self : a ∈ r.hood w a := ⟨mem_disc_self, cell_self⟩

theorem hood_cell (h : b ∈ r.hood w a) : b.2 ∈ r.cellXY w a.2 := h.2

theorem hood_radial (h : b ∈ r.hood w a) : r.c.Radial r.center w a.2.1 b.2.1 :=
  cell_radial (hood_cell h)

theorem hood_anti : r.hood .regular a ⊆ r.hood .glow a :=
  fun _ h => ⟨h.1, cell_anti h.2⟩

theorem hood_eq (room : r.c.Room) (h : b ∈ r.hood w a) :
    r.hood w b = r.hood w a := by
  rw [hood_eq_prod, hood_eq_prod, disc_eq h.1, cell_eq room (hood_cell h)]

theorem tail_cell {u v : KV 4} (h : v ∈ (r.width w u).cart u) :
    tailXY v ∈ r.cellXY w (tailXY u) :=
  ⟨disc_anti (le_max_left _ _) h.2.2.1, h.2.2.2⟩

end Road

namespace Chance
variable {c : Chance}

namespace Room
variable (r : c.Room)
include r

theorem flag_y : c.flagFee < c.yCore := by eprice [c.y.pos, r.1]

theorem flag_normal (a w x) : c.flagFee < c.normalWidth a w x :=
  lt_of_lt_of_le (by eprice [c.y.pos, r.1]) (r.normal_ge ..)

end Room
end Chance

namespace Road
variable {r : Road} {w : GaugeWidth} {x y : K × K} {a b : Spool.Place}

theorem cell_yCore (h : y ∈ r.cellXY w x) : y.2 ∈ disc r.c.yCore x.2 :=
  disc_anti (r.c.yCore_le ..) h.2

theorem cell_flag (room : r.c.Room) (h : y ∈ r.cellXY w x) :
    y ∈ disc r.c.flagFee x :=
  (mem_disc.mp (disc_anti (room.flag_normal ..).le h.1)).pair
    (mem_disc.mp (disc_anti room.flag_y.le (cell_yCore h)))

theorem hood_gate (room : r.c.Room) (h : b ∈ r.hood w a) :
    (b.1.1, b.2.2) ∈ r.c.gateBall (a.1.1, a.2.2) :=
  ⟨(mem_disc.mp h.1).price.fst.mono (by eprice [r.c.y.pos]),
    (mem_disc.mp (cell_flag room (hood_cell h))).price.snd⟩

end Road

/-! ## Stability of gates and live labels -/

namespace Chance
variable {c : Chance} {x y z : K × K}

theorem gate_symm (h : y ∈ c.gateBall x) : x ∈ c.gateBall y :=
  ⟨h.1.sub_symm, h.2.sub_symm⟩

theorem gate_step (h : y ∈ c.gateBall x) (g : z ∈ c.gateBall y) : z ∈ c.gateBall x :=
  ⟨g.1.sub_trans h.1, g.2.sub_trans h.2⟩

theorem gate_eq (h : y ∈ c.gateBall x) : c.gateBall y = c.gateBall x :=
  Set.Subset.antisymm (fun _ => gate_step h) (fun _ => gate_step (gate_symm h))

end Chance

namespace Front
variable {f : Front} {c : Chance} {x y : K × K}

theorem Footprint.move (h : f.Footprint c x) (g : Price c.flagFee (y - x)) :
    f.Footprint c y := by
  obtain ⟨hx, z, hz, hp⟩ := h
  exact ⟨by simpa using g.fst.add hx, z, hz, Price.sub_trans g.snd hp⟩

theorem Inner.move (h : f.Inner c x) (g : y ∈ c.gateBall x) : f.Inner c y :=
  fun _ hz => h _ (Chance.gate_step g hz)

theorem Outer.move (h : f.Outer c x) (g : y ∈ c.gateBall x) : f.Outer c y := by
  rw [Outer, Chance.gate_eq g]
  exact h

theorem inner_gate (h : f.Inner c x) : f.gate x = 1 :=
  h _ (c.self_gateBall x)

theorem outer_gate (h : f.gate x ≠ 0) : f.Outer c x :=
  ⟨_, c.self_gateBall _, h⟩

theorem Sound.footprint (s : f.Sound c) {t x y : K} (h : f.Outer c (t, y))
    (g : Price c.flagFee x) : f.Footprint c (x, y) :=
  ⟨g, y, (s.marked h).trans_ne one_ne_zero, by rw [Prod.snd, sub_self]; exact .zero⟩

private theorem gate_add {a : K × K} :
    y + a ∈ c.gateBall (x + a) ↔ y ∈ c.gateBall x := by
  simp [Chance.gateBall]

theorem Inner.deck (h : f.Inner c x) (s : f.Sound c) {v w : K}
    (t : Turn (c.y.time.inherited * v)) (d : c.DeckY w) :
    f.Inner c (x + (v, w)) := by
  obtain ⟨w, d, rfl⟩ := d
  intro y
  rw [← sub_add_cancel y (v, c.b.a * w), gate_add, s.gate_deck t d]
  exact h _

theorem Outer.deck (h : f.Outer c x) (s : f.Sound c) {v w : K}
    (t : Turn (c.y.time.inherited * v)) (d : c.DeckY w) :
    f.Outer c (x + (v, w)) := by
  obtain ⟨w, d, rfl⟩ := d
  obtain ⟨y, g, h⟩ := h
  exact ⟨_, gate_add.mpr g, (s.gate_deck t d y).trans_ne h⟩

end Front

namespace Gateway.Won
variable {f : Gateway} (g : f.Won)
variable {n : ℕ} {w : GaugeWidth} {p q : K × K}
include g

theorem tube_move (hn : n ≤ f.c.wall) (h : q ∈ f.road.cellXY w p) {l}
    (t : f.road.tube l n p) : f.road.tube l n q :=
  (((g.rays l).here hn t).stable w).tube h

theorem cross_move (h : q ∈ f.road.cellXY w p) {τ} (c : f.Cross τ p) : f.Cross τ q :=
  fun i => g.tube_move le_rfl h (c i)

variable {x y t x' y' t' : K} {ℓ : f.register.Label}

theorem live_move (r : f.c.Room) (hn : n ≤ f.c.wall)
    (c : (x', y') ∈ f.road.cellXY w (x, y)) (b : (t', y') ∈ f.c.gateBall (t, y))
    (h : f.road.LiveAt n ℓ t x y) :
    f.road.LiveAt n ℓ t' x' y' where
  toAllowed := h.toAllowed
  inner e := (h.inner e).move b
  outer e := (h.outer e).move b
  tube e := g.tube_move hn c (h.tube e)
  coupon e k := (h.coupon e k).move b
  halo e := (h.halo e).trans ((Road.cell_radial c).halo r)

theorem live_hood (r : f.c.Room) (hn : n ≤ f.c.wall) {u v : Spool.Place}
    (c : v ∈ f.road.hood w u)
    (h : f.road.LiveAt n ℓ u.1.1 u.2.1 u.2.2) :
    f.road.LiveAt n ℓ v.1.1 v.2.1 v.2.2 :=
  g.live_move r hn (w := w) (x := u.2.1) (y := u.2.2) (t := u.1.1)
    (Road.hood_cell c) (Road.hood_gate (r := f.road) (a := u) (b := v) r c) h

end Gateway.Won

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
