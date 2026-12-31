module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetGalley
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetSlipway

/-!
# Patrols

Zone layout and motion dossiers of `Coin`. See ADS `rgeo` (protection,
separator). In particular the cut for the twin renewals: through
wall ranks only, and hence near the poles it really can cut through
the lee zone. For protection we need a sign at a last crossing.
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
open Room.Zones (capped)

local notation "Loc" => KV 4
variable [Zoom]

/-! ## Caps and fees -/

/-- Take a last downward crossing witnessing loss of a cap. -/
theorem last_cap [IntegrationTheory] [GenericTheory]
    {a b : K} (ab : a ≤ b) {f} (hl : LiftsOn f (Set.Icc a b))
    {u v : ℝ} (ha : ¬ capped (f a) u) (hb : capped (f b) u) (hv : u < v) :
    ∃ t ∈ Set.Ico a b, f t ∈ Set.Icc (K.real u) (K.real v) ∧
      ∀ s ∈ Set.Ioc t b, f s < f t := by
  unfold capped at ha
  push Not at ha
  obtain ⟨w, hw, h⟩ := ha
  have rv := lt_min hv hw
  obtain ⟨z, hz, hz'⟩ := exists_between rv
  obtain ⟨t, ht, ft, last⟩ := lastLeap ab hl (l := K.real z) (r := K.real (min v w))
    (by kettle [hz']) (by kettle [h]) (hb z hz)
  exact ⟨t, ht, by kettle [ft, hz], last⟩

/-- Move a little to the right, keeping also a price on the travel. -/
theorem poke {a b : K} (ab : a < b) {f : K → K} {y}
    (hf : HasDifZ f a 1 y) (pos : 0 < y)
    {trace : K → Pin} {d} (ht : HasDifZ trace a 1 d) (p : ℝ) :
    ∃ u ∈ Set.Ioc a b, f a < f u ∧ High p (trace u - trace a) := by
  obtain ⟨m, l⟩ := exists_low pos.ne'
  obtain ⟨n, h⟩ := eventually_puncturedZ_zero_iff.mp
    ((hf.limZ (m + 1)).and (ht.limZ_value (p + 1)))
  simp only [smul_eq_mul, mul_one] at h
  let v := min (mon n) (b - a)
  have vp : 0 < v := lt_min (mon_pos n) (sub_pos.mpr ab)
  obtain ⟨price, tr⟩ := h v ((ExactPrice.mon n).price.of_le vp.le (min_le_left ..)) vp.ne'
  exact ⟨a + v,
    ⟨lt_add_of_pos_right _ vp, le_sub_iff_add_le'.mp (min_le_right ..)⟩,
    by kettle (units := [vp]) [(price.high (lt_add_one m)).abs_lt l, pos],
    tr.high (lt_add_one p)⟩

theorem price_pin {r} {x y : Loc} (h : Price r (y - x)) (v : K) :
    Price r ((v, y) - (v, x)) :=
  Price.pair (a := v - v) (by rw [sub_self]; exact Price.zero) h

theorem eligible {a} (ha : a ∈ bids) : a ∈ fees := by kettle [ha]

/-- Invert `loosen`. -/
def relax (a : ℝ) := max a (a / 0.7)

theorem relaxed {a} (ha : a ∈ bids) : relax a ∈ fees := by
  unfold relax
  kettle [ha]

theorem clip_cap {a} (ha : a ∈ fees) (z : K) : capped (clip z) a ↔ capped z a := by
  unfold clip
  kettle [ha]

theorem loose_cap (a) (z : K) : capped (loosen z) a ↔ capped z (relax a) := by
  unfold loosen relax
  kettle

theorem cap_max (a) (z t : K) : capped (max z t) a ↔ capped z a ∧ capped t a := by kettle

theorem cap_min (a) (z t : K) : capped (min z t) a ↔ capped z a ∨ capped t a := by kettle

section

/-- A pass at cost width w. -/
def Pass (w : K) (a : ℝ) (k : K) := capped (k / w - 20) a

variable {w k : K} {a : ℝ}

theorem Pass.le (h : Pass w a k) (hw : 0 < w) (ha : a ∈ bids) :
    k ≤ 31 * w := by
  kettle (units := [hw]) [h, ha]

theorem pass (hw : 0 < w) (ha : a ∈ bids) (hk : k ≤ 10 * w) :
    Pass w a k := by
  kettle (units := [hw]) [hk, ha]

theorem pass_nonpos (hw : 0 < w) (ha : a ∈ bids) (hk : k ≤ 0) :
    Pass w a k :=
  pass hw ha (by kettle [hw, hk])

end

omit [Zoom] in
theorem wide_slots {X : Token} (h : used .wide X.role.rank) :
    X.role = .bridge ∨ X.role = .wall := by
  have k := h rfl
  revert k
  cases X.role <;> decide

variable [Request] [Design] [Forecast] [PiecerAll]

theorem cost_cap (e : Coupon) {a} (ha : a ∈ fees) (j d w x) :
    capped (cost e j d w x) a ↔
      ∀ X : Token, X.Valid → X.rank ≤ j → capped (value e X d w x) a := by
  constructor
  · intro h X v r
    have le : min 20 (value e X d w x) ≤ cost e j d w x :=
      le_through_iff.mpr ⟨min_le_left .., .inr ⟨X, v, r, min_le_right ..⟩⟩
    kettle [le, h, ha]
  · intro h s hs
    exact through_le_iff.mpr (.inr ⟨by kettle [ha, hs], fun X v r => h X v r s hs⟩)

variable [Block] [Grain] [Peaks] [Iron] [Loom] [Facia] [Press]

namespace Purse
variable {e : Coupon} (g : Purse e)
include g

local notation "H" => e.y.hall

variable {a : ℝ} {j : ℤ} {v : K} {x : Loc}

theorem placeDay (d) : (e.day d).hall = H := by
  cases d
  · rfl
  · exact g.place

theorem lee_day (d j a x v) :
    x ∈ lee (e.day d) v j a ↔ far H x ∧ capped (cost e j d false (v, x)) a := by
  rw [← g.through j d (v, x)]
  change far (e.day d).hall x ∧ _ ↔ _
  rw [g.placeDay]

/-- Through the second rank and higher: low implies a gap.
We're kept away from the geographical cutoff rim. -/
theorem escape {d w} (ha : a ∈ fees) (hj : 4 ≤ j)
    (h : capped (cost e j d w (v, x)) a)
    (hx : 0.97 * (H).d ^ s 630 ≤ (H).level x) :
    2 * (H).d ^ s 630 < (H).level x := by
  by_contra! low
  obtain ⟨X, hX, c, r⟩ := g.belt d w (v, x) ⟨hx, low⟩
  kettle [ha, c, (cost_cap e ha ..).mp h X hX (r.trans hj)]

theorem shore_escape {d w} (ha : a ∈ fees) (hj : 4 ≤ j)
    (h : capped (cost e j d w (v, x)) a) (hx : far H x) :
    2 * (H).d ^ s 630 < (H).level x :=
  g.escape ha hj h (by kettle [hx, g.dust (s 630)])

theorem water_iff {d w} (ha : a ∈ fees) (hj : 4 ≤ j)
    (h : capped (cost e j d w (v, x)) a) {b} (hb : b ∈ fees) :
    capped (water H x) b ↔ far H x := by
  have p := (g.dust (s 630)).1
  unfold water
  constructor
  · intro hx
    have hi := g.escape ha hj h (by kettle (units := [p]) [hx, hb])
    kettle [p, hi]
  · intro hx
    kettle (units := [p]) [g.shore_escape ha hj h hx, hb]

/-! ## Splitting the final lee -/

theorem zone_iff (ha : a ∈ fees) (P) :
    x ∈ Wallet.zone e.y v P a ↔ far H x ∧ side H P x ∧
      capped (cost e 9 false (P == .wide) (v, x)) a := g.zone false P (v, x) ha

theorem zone_high (P) (hx : x ∈ Wallet.zone e.y v P 10) :
    (H).d ^ s 630 < (H).level x := by
  have f : (10 : ℝ) ∈ fees := by kettle
  obtain ⟨hx, _, c⟩ := (g.zone_iff f _).mp hx
  kettle [g.shore_escape f (show (4 : ℤ) ≤ 9 from by decide) c hx, g.dust (s 630)]

theorem lower_zone (hx : x ∈ Wallet.zone e.y v .lower 10) :
    (H).R x < cut x - 2 * p ^ 30 :=
  g.clear (a := 10) (x := (v, x)) (d := false) (P := .lower) (by kettle) hx

theorem nest_zone (ha : a ∈ fees) (hx : x ∈ Wallet.zone e.y v .upper a) :
    x ∈ Wallet.zone e.y v .wide a := g.nest false ha (show (v, x) ∈ _ from hx)

theorem split_zone (v) (ha : a ∈ fees) :
    Wallet.zone e.y v .upper a ∪ Wallet.zone e.y v .lower a = lee e.y v 9 a := by
  ext x
  rw [Set.mem_union, g.zone_iff ha, g.zone_iff ha]
  rw [show e.y = e.day false from rfl, g.lee_day]
  constructor
  · rintro (⟨f, _, c⟩|⟨f, _, c⟩) <;> exact ⟨f, c⟩
  rintro ⟨f, c⟩
  rcases le_total (cut x) ((H).R x) with hi|lo
  · exact .inl ⟨f, hi, c⟩
  · exact .inr ⟨f, lo, c⟩

/-! ## High and low -/

theorem clear_sky {d} (ha : a ∈ fees) (v j)
    (hx : far H x)
    (h : ((H).R x ∉ Set.Icc 0.001 0.8) ∨ -0.5 < (H).off x) :
    x ∈ lee (e.day d) v j a := by
  refine (g.lee_day ..).mpr ⟨hx, (cost_cap e ha ..).mpr ?_⟩
  intro X v' _
  by_contra c
  have k := g.settle (x := (v, x)) v' ⟨d, .inr (by kettle [c, ha])⟩
  exact h.elim (fun k' => k' k.annulus) k.off.not_gt

theorem high_R (hx : 3.1995 ≤ srad x) : 2 ≤ (H).R x := by
  apply (mul_le_mul_iff_left₀ g.s_pos).mp
  kettle [g.revenue x, g.tiny, hx]

theorem outer (ha : a ∈ fees) (hx : 3.1995 ≤ srad x) (d v j) :
    x ∈ lee (e.day d) v j a :=
  g.clear_sky ha v j
    (g.far_free (g.high_free (by kettle [g.high_R hx]))).le
    (.inl (by kettle [g.high_R hx]))

theorem above (ha : a ∈ fees) (v) (hx : 3.1995 ≤ srad x) :
    x ∈ Wallet.zone e.y v .upper a := by
  obtain ⟨f, c⟩ := (g.lee_day ..).mp (g.outer ha hx false v 9)
  exact (g.zone_iff ha _).mpr ⟨f, show cut x ≤ (H).R x by kettle [g.high_R hx, g.coast x, crumbs], c⟩

theorem below_zone (ha : a ∈ fees) (v)
    (hx : (H).R x ≤ 0.00045 ∨ -0.11 ≤ (H).off x) :
    x ∈ Wallet.zone e.y v .lower a := by
  have far : far H x := by
    unfold far
    by_contra! h
    have k := g.main (x := x) (by kettle [h, g.dust (s 630)])
    kettle [k, hx]
  obtain ⟨_, c⟩ := (g.lee_day ..).mp
    (g.clear_sky (d := false) ha v 9 far (by kettle [hx]))
  refine (g.zone_iff ha _).mpr ⟨far, show (H).R x ≤ cut x from ?_, c⟩
  rcases hx with h | h
  · kettle [h, g.coast x]
  kettle [g.satellite (x := x) (by kettle [h]), g.coast x]

/-! ## Twin and treat -/

/-- Membership on either day, opening the cut and cost criteria. -/
theorem twin_iff (d) (ha : a ∈ bids) :
    x ∈ (e.day d).twin v a ↔ x ∈ lee (e.day d) v 8 (relax a) ∧
      Pass (breadth (e.day d)) a ((H).R x - cut x) := by
  rw [g.lee_day]
  change capped (((e.day d).atlas v).twin x) a ↔ _
  rw [g.atlas]
  change capped (clip (max (max (loosen (cost e 8 d false (v, x))) (water H x)) _)) a ↔ _
  rw [clip_cap (eligible ha), cap_max, cap_max, loose_cap]
  refine and_congr ?_ Iff.rfl
  rw [and_comm (a := far _ _)]
  exact and_congr_right (fun h => g.water_iff (relaxed ha)
    (show (4 : ℤ) ≤ 8 from by decide) h (eligible ha))

theorem treat_iff (d) (ha : a ∈ bids) :
    x ∈ (e.day d).treat v a ↔ Pass (breadth (e.day d)) a ((H).off x - 0.5) ∧
      (x ∈ (e.day d).twin v a ∨ Pass (breadth (e.day d)) a (3.32 - srad x)) := by
  change capped (reliefX (e.day d) v x) a ↔ _
  rw [g.treat, Zinc.treat, clip_cap (eligible ha), cap_max, cap_min]
  rfl

theorem original : 0 < breadth e.y ∧ High 0 (breadth e.y) := g.wide false

theorem twin (ha : a ∈ bids) :
    x ∈ e.y.twin v a ↔ x ∈ lee e.y v 8 (relax a) ∧
      Pass (breadth e.y) a ((H).R x - cut x) := g.twin_iff false ha

theorem treatment (ha : a ∈ bids) :
    x ∈ e.y.treat v a ↔ Pass (breadth e.y) a ((H).off x - 0.5) ∧
      (x ∈ e.y.twin v a ∨ Pass (breadth e.y) a (3.32 - srad x)) := g.treat_iff false ha

theorem lower_to_twin {b} (ha : a ∈ bids) (hb : b ∈ bids) (ab : a ≤ relax b)
    (hx : x ∈ Wallet.zone e.y v .lower a) :
    x ∈ e.y.twin v b := by
  obtain ⟨f, side, c⟩ := (g.zone_iff (eligible ha) _).mp hx
  change (H).R x ≤ cut x at side
  change capped (cost e 9 false false (v, x)) a at c
  refine (g.twin hb).mpr ⟨(g.lee_day false ..).mpr ⟨f, ?_⟩,
    pass_nonpos g.original.1 hb (sub_nonpos.mpr side)⟩
  have le : cost e 8 false false (v, x) ≤ cost e 9 false false (v, x) :=
    through_mono (show (8 : ℤ) ≤ 9 from by decide)
  kettle [ab, c, le]

theorem renew (ha : a ∈ bids) (hx : x ∈ e.y.twin v a) (lo : (H).off x ≤ 0.2) :
    x ∈ e.y.treat v a :=
  (g.treatment ha).mpr ⟨pass_nonpos g.original.1 ha (by kettle [lo]), .inl hx⟩

theorem outward (ha : a ∈ bids) (h : Pass (breadth e.y) a (3.32 - srad x)) :
    3.1995 ≤ srad x := by
  kettle [h.le g.original.1 ha, g.original.2]

theorem treat_lee (ha : a ∈ bids) (hx : x ∈ e.y.treat v a) :
    x ∈ lee e.y v 8 (relax a) := by
  rcases ((g.treatment ha).mp hx).2 with h | h
  · exact ((g.twin ha).mp h).1
  exact g.outer (relaxed ha) (g.outward ha h) false v _

theorem wick (ha : a ∈ bids) (hx : srad x ≤ 2.881) : x ∈ e.y.treat v a := by
  have lo : (H).R x ≤ 0 := by
    apply (mul_le_mul_iff_left₀ g.s_pos).mp
    kettle [g.revenue x, hx]
  exact g.renew ha
    (g.lower_to_twin ha ha (le_max_left ..)
      (g.below_zone (eligible ha) v (.inl (by kettle [lo]))))
    (by kettle [g.low_free (x := x) (by kettle [lo])])

/-! ## Patch -/

/-- Salt keeps the lee out. -/
theorem salted (ha : a ∈ fees) (hx : x ∈ lee e.y v 8 a) (hu : u x ≤ 0.67)
    (near : |(H).R x - 0.116| ≤ 0.61 * ep) :
    u x < 0.33 := by
  by_contra! high
  obtain ⟨X, v', r, p⟩ := g.salt (v, x) ⟨high, hu⟩ near
  have rk : X.rank ≤ 8 := by unfold Token.rank; rw [r]; decide
  kettle [(cost_cap e ha ..).mp (g.center (x := (v, x)) hx) X v' rk, p, ha]

theorem no_patch_wide (hx : x ∈ patch e.y) : x ∉ Wallet.zone e.y v .wide 10 := by
  intro h
  kettle [g.wide_zone h, g.patch_gap hx, g.dust (s 271.7)]

theorem patch_area (hx : x ∈ patch e.y) : srad x ∈ Set.Icc 2.99 3.01 :=
  g.shell (by kettle [hx.1, crumbs])

section
variable [AxK.Theory]

theorem patch_site (hx : x ∈ patch e.y) (ha : a ∈ fees) (lee : x ∈ lee e.y v 8 a) :
    u x < 0.33 :=
  g.salted ha lee (by kettle [g.patch_cap hx]) (by kettle [hx.1, crumbs])

theorem no_patch_twin (hx : x ∈ patch e.y) (ha : a ∈ bids) :
    x ∉ e.y.twin v a := by
  intro h
  obtain ⟨low, c⟩ := (g.twin ha).mp h
  have flat := cut_flat_polar (x := x) (by kettle [g.patch_area hx])
    (by kettle [g.patch_site hx (relaxed ha) low])
  kettle [c.le g.original.1 ha, flat, hx.1, g.original.2, Grain.ep_pos]

theorem no_patch_treat (hx : x ∈ patch e.y) (ha : a ∈ bids) :
    x ∉ e.y.treat v a := by
  intro h
  rcases ((g.treatment ha).mp h).2 with twin|out
  · exact g.no_patch_twin hx ha twin
  kettle [g.outward ha out, g.patch_area hx]

/-- The shore dossier. -/
theorem shore (v : K) : Shore e.y v := by
  have ha : 10 ∈ bids := by kettle
  have f := eligible ha
  have sub : lee e.y v 8 (relax 10) ⊆ lee e.y v 8 17 := by
    intro x hx
    unfold relax at hx
    kettle [hx]
  exact {
    split := fun b => g.split_zone v (eligible b)
    apart := Set.disjoint_left.mpr (by
      intro x high low
      kettle [g.wide_zone (g.nest_zone f high), g.lower_zone low, g.wedge x, g.dust (s 271.7)])
    nest := fun b _ => g.nest_zone (eligible b)
    high := fun P => g.zone_high P
    wide := by
      intro x hx
      obtain ⟨high, r⟩ := g.wide_high hx
      rw [← lat_eq (by kettle [r])]
      exact ⟨high, (g.wide_zone hx).le, (g.high_free (by kettle [high])).2⟩
    lower := fun _ => g.lower_to_twin ha (by kettle) (by unfold relax; kettle)
    wick := fun _ => g.wick (by kettle)
    renewal := fun b _ hx => g.renew b hx.1 hx.2
    twin := fun _ hx => sub (((g.twin ha).mp hx).1)
    treat := fun _ hx => sub (g.treat_lee ha hx)
    off := by
      intro x hx
      kettle [((g.treatment ha).mp hx).1.le g.original.1 ha, g.original.2]
    above := fun _ => g.above (by kettle) v
    below := fun _ => g.below_zone (by kettle) v
    patch_treat := Set.disjoint_right.mpr (fun _ hx => g.no_patch_treat hx ha)
    patch_zone := fun P => Set.disjoint_right.mpr (by
      intro x hx h
      cases P
      · exact g.no_patch_wide hx h
      · exact g.no_patch_wide hx (g.nest_zone f h)
      · exact g.no_patch_twin hx ha (g.lower_to_twin ha ha (le_max_left ..) h)) }

end

/-! ## Motions -/

theorem trace_deriv [ArcTheory] {w X} (m : Sleet e X w) {t} (ht : t ∈ w.span) :
    HasDifZ w.trace t 1 (0, w.velocity t) :=
  (HasDifZ.const _).pair (((g.walks m).hol ht).hasDifZ 1)

/-- Outside pole latitude, the separator is itself roofed by
rank ≤8. -/
theorem low_latitude (ha : a ∈ fees) (hx : x ∈ lee e.y v 8 a)
    (r : Zinc.roof H x) : u x < 0.30 := by
  by_contra! high
  obtain ⟨X, hX, won, rank⟩ := g.roof (x := (v, x)) r false false
  kettle [ha, won, (cost_cap e ha ..).mp (g.center (x := (v, x)) hx) X hX (rank high)]

theorem over_cut (h : |(H).R x - cut x| ≤ 31 * breadth e.y) :
    Zinc.roof H x := by
  unfold Zinc.roof
  kettle [h, g.wedge x, g.dust (s 271.7), g.original.2,
    pow_pos Grain.pos 30]

/-- Polar point in rank-8 lee is ready for a long query. -/
theorem anchor8 (ha : a ∈ fees) (hx : x ∈ lee e.y v 8 a)
    (pol : Zinc.polar x) : Anchor e (long 8 (v, x)) := by
  apply g.anchor
  · exact {
      rank := by change (8 : ℤ) ∈ Set.Icc 3 9; constructor <;> decide
      far := .inl hx.1
      high := fun _ => .inr ⟨show (8 : ℤ) ≤ 8 from le_rfl, pol⟩
      wide := by intro h; cases h }
  · change capped (cost e 8 false false (v, x)) _
    kettle [g.center (x := (v, x)) hx, ha]

variable {X : Token} {w : Walk}

section
variable [AxK.Theory] [ArcTheory]

/-- At the separating cut, in lee, only a wall motion is possible
(among the first eight ranks). And it must enter the upper side. -/
theorem advance_cut (ha : a ∈ fees) (m : Sleet e X w) (r : X.rank ≤ 8)
    {t} (t0 : 0 ≤ t) (t1 : t < w.length)
    (hx : w.run t ∈ lee e.y w.v 8 a)
    (hc : |(H).R (w.run t) - cut (w.run t)| ≤ 31 * breadth e.y) :
    ∃ b ∈ Set.Ioc t w.length,
      (H).R (w.run t) - cut (w.run t) < (H).R (w.run b) - cut (w.run b) := by
  have ht : t ∈ w.span := ⟨t0, t1.le⟩
  have v := m.step.valid
  have lat := g.low_latitude ha hx (g.over_cut hc)
  have rank : X.rank = 8 := by
    by_contra! ne
    have j : 0.67 < u (w.run t) := g.inland v (by omega) (w.trace t) (m.wet ht)
    kettle [j, lat]
  have pol : Zinc.polar (w.run t) :=
    ⟨show |srad (w.run t) - 3| ≤ 0.45 by kettle [g.along m ht], by kettle [lat]⟩
  have due : Due e (long 8 (w.trace t)) X :=
    ⟨v, r, g.anchor8 ha hx pol, w.trace t, .inl rfl, w.day, .inr (.inr (m.flag t ht))⟩
  have two : 2 ≤ srad (w.run t) := by kettle [g.along m ht]
  have flat := cut_flat_polar two (by kettle [lat])
  have pos := (g.wall v rank).2.1 w m t ht lat.le
    (by kettle [hc, flat, g.original.2, Grain.ep_pos]) due
  obtain ⟨b, hb, rise, tr⟩ := poke t1
    (((hol_R H two).comp ((g.walks m).hol ht)).hasDifZ 1) pos
    (g.trace_deriv m ht) 0
  have h : b ∈ w.span := ⟨t0.trans hb.1.le, hb.2⟩
  have small : High 0 (w.run b - w.run t) := tr.snd
  have eq := cut_flat_polar (x := w.run b) (by kettle [g.along m h])
    (by kettle [lat, u_high small two])
  exact ⟨b, hb, by kettle [rise, eq, flat]⟩

variable [GenericTheory] [IntegrationTheory]

theorem twin_motion (ha : a ∈ bids) (m : Sleet e X w) (r : X.rank ≤ 8)
    (hy : w.run w.length ∈ e.y.twin w.v a) :
    w.run 0 ∈ e.y.twin w.v a := by
  obtain ⟨ly, c⟩ := (g.twin ha).mp hy
  have low {t} := g.earlier m (relaxed ha) (by decide) ly (t := t)
  refine (g.twin ha).mpr ⟨low m.left, ?_⟩
  by_contra out
  have hl : LiftsOn (fun t => ((H).R (w.run t) - cut (w.run t)) / breadth e.y - 20) w.span := by
    simp only [div_eq_mul_inv]
    have k := (g.walks m).regular.post ((lifts_R H).sub g.cut_profile.lifts)
    exact (k.mul (.const _)).sub (.const _)
  obtain ⟨t, ht, score, last⟩ := last_cap m.step.length.le hl out c (show a < 11 by kettle [ha])
  obtain ⟨b, hb, rise⟩ := g.advance_cut (relaxed ha) m r ht.1 ht.2 (low ⟨ht.1, ht.2.le⟩)
    (by kettle (units := [g.original.1]) [score, ha])
  exact (last b hb).not_gt
    (sub_lt_sub_right ((div_lt_div_iff_of_pos_right g.original.1).mpr rise) _)

theorem treat_motion (ha : a ∈ bids) (m : Sleet e X w) (r : X.rank ≤ 8)
    (hy : w.run w.length ∈ e.y.treat w.v a) :
    w.run 0 ∈ e.y.treat w.v a := by
  rcases ((g.treatment ha).mp hy).2 with twin|out
  · have off : (H).off (w.run 0) ≤ -0.5 :=
      (g.settle (x := w.trace 0) m.step.valid (m.wet m.left)).off
    exact g.renew ha (g.twin_motion ha m r twin) (by kettle [off])
  · exfalso
    kettle [g.outward ha out, g.along m m.right]

end

/-! ## Patrol -/

theorem no_snag {w : Bool} (ha : a ∈ fees) {k : ℤ} (rk : 8 ≤ k)
    (hx : far H x) (c : capped (cost e k false w (v, x)) a)
    (d j) : ¬ snag (e.day d) v j x := by
  intro h
  obtain ⟨X, hX, r, n⟩ := g.buried h hx w
  kettle [(cost_cap e ha ..).mp c X hX (r.trans rk), ha, n]

theorem lee_clear (ha : a ∈ fees) (hx : x ∈ lee e.y v 8 a)
    (d j) : ¬ snag (e.day d) v j x :=
  g.no_snag ha le_rfl hx.1 (g.center (x := (v, x)) hx) d j

theorem secured (v d j) (U : K → Set Loc)
    (test : ∀ X w, X.role.rank = j → Sleet e X w →
      w.run w.length ∈ U w.v → w.run 0 ∈ U w.v) :
    secure (e.day d) v j (U v) := by
  intro x y h
  obtain rfl|⟨X, w, r, m, _, rfl, rfl, rfl⟩ := g.sway h
  · exact id
  exact test X w r m

theorem guard_zone (v) (ha : a ∈ fees) (P j) (u : used P j) :
    Guard e v j (Wallet.zone e.y v P a) where
  clear d := by
    intro x hx
    obtain ⟨far, _, c⟩ := (g.zone_iff ha _).mp hx
    exact g.no_snag ha (by decide) far c d j
  secure d := g.secured v d j (fun t => Wallet.zone e.y t P a) (by
    rintro X w rfl m
    refine g.movement_zone (P := P) m.step ha ?_ 0 m.left _ ⟨m.right.1, le_rfl⟩
    rintro rfl; exact ⟨m.swing, wide_slots u⟩)

theorem lee_expires {k : ℤ} (j : Year.Rank) (r : (j.val : ℤ) ≤ k) :
    expires e.y v j (lee e.y v k (-8.1)) := by
  intro x hx alive
  obtain ⟨X, rfl, v', flag⟩ := g.live (d := false) alive
  exact g.dark v' r hx flag

theorem zone_expires (P j) (u : used P j) :
    expires e.y v j (Wallet.zone e.y v P (-9)) := by
  intro x hx alive
  obtain ⟨X, rfl, v', flag⟩ := g.live (d := false) alive
  have h : x ∈ Wallet.zone e.y v P (-8.1) := by kettle [hx]
  by_cases p : P = .wide
  · subst P
    have r := wide_slots u
    refine g.dark_wide (d := false) (x := (v, x)) v' ?_ ?_ h flag <;>
      intro k <;> rw [k] at r <;> rcases r with _ | _ <;> contradiction
  obtain ⟨f, _, c⟩ := (g.zone_iff (by kettle) _).mp h
  rw [show (P == .wide) = false by simpa using p] at c
  exact g.lee_expires _ X.rank_mem.2 ((g.lee_day false ..).mpr ⟨f, c⟩) alive

theorem wide_expires (d j) (hj : j < 6) :
    expires (e.day d) v j (Wallet.zone e.y v .wide 10) := by
  intro x hx alive
  obtain ⟨X, rfl, v', flag⟩ := g.live alive
  have rank : X.rank ≤ 5 := by
    change X.role.rank.val < 6 at hj
    unfold Token.rank; omega
  have small : (H).R x < Zinc.peak x - (H).d ^ s 262 :=
    (g.first v' rank).2 (v, x) ⟨d, .inl flag⟩
  kettle [g.wide_zone hx, small, g.dust (s 262), g.finer (s 262) (s 271.7)]

/-- Renewal across the changing widths. -/
theorem pass_start (pair : e.pair) {k}
    (h : Pass (breadth e.z) 10 k) :
    Pass (breadth e.y) (-9) k := by
  have p : 0 < breadth e.z := (g.wide true).1
  exact pass g.original.1 (by kettle)
    (by kettle [h.le p (by kettle), g.slimmer pair, p])

theorem promise_twin (pair : e.pair) (hx : x ∈ e.z.twin v 10) :
    x ∈ e.y.twin v (-9) := by
  have b : 10 ∈ bids := by kettle
  obtain ⟨lee, c⟩ := (g.twin_iff true b).mp hx
  have earlier : x ∈ Wallet.lee e.y v 8 (-17.6) :=
    g.advance pair (relaxed b) (show (3 : ℤ) ≤ 8 from by decide)
      (show (v, x) ∈ _ from lee)
  exact (g.twin (by kettle)).mpr
    ⟨by unfold relax; kettle [earlier], g.pass_start pair c⟩

theorem promise_treat (pair : e.pair) (hx : x ∈ e.z.treat v 10) :
    x ∈ e.y.treat v (-9) := by
  obtain ⟨c, h⟩ := (g.treat_iff true (show 10 ∈ bids by kettle)).mp hx
  exact (g.treatment (by kettle)).mpr ⟨g.pass_start pair c,
    h.imp (g.promise_twin pair) (g.pass_start pair)⟩

theorem expires_nine (j : Year.Rank) (hj : j ≤ 8)
    (hx : x ∈ lee e.y v 8 (relax (-9))) :
    ¬ alive e.y v j x :=
  g.lee_expires (k := 8) j (by exact_mod_cast (show j.val ≤ 8 from hj))
    (by unfold relax at hx; kettle [hx])

/-- Patrols through motions on either day. -/
theorem patrol [AxK.Theory] [ArcTheory] [IntegrationTheory] [GenericTheory] (v) :
    Patrol e v := by
  have rank {X : Token} (h : X.role.rank ≤ 8) : X.rank ≤ 8 := by
    unfold Token.rank; exact_mod_cast (show X.role.rank.val ≤ 8 from h)
  have b : (-9 : ℝ) ∈ bids := by kettle
  exact {
    lee := fun {a k} ha hk d j => g.secured v d j (fun v => lee e.y v k a)
      (fun _ _ _ m hx => g.earlier m ha hk hx m.left)
    lee_exp := fun _ => g.lee_expires
    zone := fun ha => g.guard_zone v (eligible ha)
    zone_exp := g.zone_expires
    wide_exp := g.wide_expires
    twin := fun {a} ha j hj => {
      clear := fun d _ hx => g.lee_clear (relaxed ha) (((g.twin ha).mp hx).1) d j
      secure := fun d => g.secured v d j (fun v => e.y.twin v a) (by
        rintro X w rfl m
        exact g.twin_motion ha m (rank hj)) }
    treat := fun {a} ha j hj => {
      clear := fun d _ hx => g.lee_clear (relaxed ha) (g.treat_lee ha hx) d j
      secure := fun d => g.secured v d j (fun v => e.y.treat v a) (by
        rintro X w rfl m
        exact g.treat_motion ha m (rank hj)) }
    twin_exp := fun j hj _ hx => g.expires_nine j hj (((g.twin b).mp hx).1)
    treat_exp := fun j hj _ hx => g.expires_nine j hj (g.treat_lee b hx)
    located := by
      intro j x hx
      obtain ⟨X, _, hX, flag⟩ := g.live (d := false) hx
      have wet : Wet e X (v, x) := ⟨false, .inl flag⟩
      exact ⟨(g.settle (x := (v, x)) hX wet).annulus, g.wet_shell (x := (v, x)) hX wet⟩
    promise := by
      intro pair P p x hx
      have h := g.advance_zone P pair (show 10 ∈ fees by kettle)
        (show (v, x) ∈ _ from hx)
      rw [ite_eq_right p] at h
      change x ∈ Wallet.zone e.y v P (-17.6) at h
      kettle [h]
    promise_wide := by
      intro pair a ha x hx
      have h := g.advance_zone .wide pair (eligible ha) (show (v, x) ∈ _ from hx)
      rw [ite_eq_left rfl] at h
      exact h
    promise_twin := fun pair _ => g.promise_twin pair
    promise_treat := fun pair _ => g.promise_treat pair }

/-! ## Pads -/

theorem buffer (v) {k} (hk : 4 ≤ k) (ha : a ∈ fees)
    (margin : e.y.slip.x * c 99 ≤ e.y.slip.x * c 99.9) :
    pad e.y (lee e.y v k a) := by
  intro x hx y hy
  have c := g.center (x := (v, x)) hx
  have high := g.shore_escape ha hk c hx.1
  have p := (High.price hy).mono margin
  refine ⟨by kettle [g.frame.width.level p, high], ?_⟩
  exact ((g.frame.width.through (x := (v, x)) (y := (v, y)) (price_pin p v) k).cap ha).mp hx.2

variable [AxK.Theory] (age : e.y.slip.age = 0) {y : Loc}
include age

theorem R_high {q} (h : High (T.sVal + q) (y - x)) :
    High q ((H).R y - (H).R x) := by
  have r := (radius_high h).div (g.early age).2.1.low
  rw [add_sub_cancel_left] at r
  simpa only [Hall.R, ← sub_div, sub_sub_sub_cancel_right] using! r

variable [GenericTheory]

omit [AxK.Theory] in
theorem cut_price (h : Price (T.sVal + s 289) (y - x)) :
    Price (s 289) (cut y - cut x) := by
  have p := (Cart.price_size.mpr h).div (g.early age).2.1.low
  rw [add_sub_cancel_left] at p
  apply p.of_abs_le
  apply le_trans _ (le_abs_self _)
  rw [le_div_iff₀ g.s_pos, mul_comm]
  exact (g.cut_profile.lip y x).trans (by kettle [Cart.size_nonneg (y - x)])

theorem pass_padded (h : High (T.sVal + s 289) (y - x))
    (hx : Pass (breadth e.y) a ((H).R x - cut x)) :
    Pass (breadth e.y) a ((H).R y - cut y) := by
  have r := (g.R_high age h).price.sub (g.cut_price age h.price)
  rw [sub_sub_sub_comm] at r
  have high := (r.div (g.early age).2.2.1.low).high
    (show 0 < (s 289 : ℝ) - s 274 by eprice [])
  rw [sub_div] at high
  kettle [high, hx]

/-- Buffered lee at polar points: any threat in the nudge scans
as a wall slot and thus has ice. -/
theorem lee_ice (h : High (T.sVal + s 289) (y - x))
    (hx : x ∈ lee e.y v 8 a) (ha : a ∈ fees)
    (belt : |srad x - 3| ≤ 0.45) (cap : u x ≤ 0.62) :
    y ∈ lee e.y v 8 a := by
  have hi := g.R_high age h
  have hc : High (s 289) (y - x) := h.mono (by eprice [])
  have uhi := u_high (hc.mono (by eprice [])) (by kettle [belt])
  have yu : u y ≤ 0.67 := by kettle [uhi, cap]
  have n : (v, y) ∈ nudge H (long 8 (v, x)) :=
    (g.nudge_of age (x := (v, x)) (y := (v, y))
      ⟨hc.price.mono (by eprice []), hi.price.mono (by eprice [])⟩)
  refine (g.lee_day false ..).mpr ⟨(g.far_free (g.polar_free (by kettle [yu]))).le,
    (cost_cap e ha ..).mpr ?_⟩
  intro X v' r
  by_contra high
  have wet : -60 ≤ value e X false false (v, y) := by kettle [high, ha]
  have rank : X.rank = 8 := by
    by_contra! ne
    exact yu.not_gt (g.inland v' (by omega) (v, y) ⟨false, .inr wet⟩)
  have due : Due e (long 8 (v, x)) X :=
    ⟨v', r, g.anchor8 ha hx ⟨belt, by kettle [cap]⟩, (v, y), n, false,
      .inl ⟨false, (by intro h; cases h), by kettle [wet]⟩⟩
  have ice := (g.wall v' rank).2.2.1 age (v, x) due (v, y) rfl hc hi
  kettle [ice, high, (cost_cap e ha ..).mp (g.center (x := (v, x)) hx) X v' r]

theorem lower (v) (x) (hx : x ∈ (CapStage.lower (H).s p (e.y.twin v 7.2)).region) :
    disc (T.sVal + s 289) x ⊆ e.y.twin v 7.2 := by
  intro y hy
  obtain ⟨b, h, t⟩ := hx
  rw [hood_iff (by kettle) (by kettle [b])] at h
  have a : 7.2 ∈ bids := by kettle
  obtain ⟨l, c⟩ := (g.twin a).mp t
  exact (g.twin a).mpr
    ⟨g.lee_ice age hy l (relaxed a) (by kettle [b]) (by kettle [h]), g.pass_padded age hy c⟩

end Purse
end

/-!
# The pillar

More of the `Coin` geometry. For birth, the radial junction and
its two gauges. In particular we need to know how a cut at a negative
fee on just the polar slot interacts with ruling movements on any
slot. Cf. ADS `rgeo`, `rell`.
-/

open Zinc AxK
open Room.Polaris (LEstd)
open Room.Zones (capped)

local notation "Loc" => KV 4

theorem rank_wall (X : Token) : X.rank = 8 ↔ X.role = .wall := by
  unfold Token.rank
  cases X.role <;> decide

theorem rank_pole (X : Token) : 8 < X.rank ↔ X.role = .pole := by
  unfold Token.rank
  cases X.role <;> decide

variable [Request] [Design] [Forecast] [Block] [Zoom]
variable [Grain] [Peaks] [PiecerAll] [Iron] [Loom] [Facia] [Press]
variable [Pole.Survey]

/-- Solo through an initial year, with depth gauges. -/
structure Pillar (e : Coupon) : Prop extends Purse e where
  age : e.y.slip.age = 0
  booking (v) : e.y.ledger v = e.y.ledger 0
  haze : (pier e.y).Haze (s 301) (pier e.y).beta

namespace Pillar
variable {e : Coupon} (g : Pillar e)
include g

local notation "P" => pier e.y
local notation "H" => e.y.hall

variable {x y : Loc} {v : K} {a : ℝ} {X Y : Token}

/-! ## Maxima -/

theorem entry (X : Token) (x : Loc) (v : K) :
    markAt e.y X.role X.index x = value e X false false (v, x) := by
  unfold markAt
  rw [← g.booking v]
  rfl

theorem mark_ge (hX : X.Valid) (v : K) (x : Loc) :
    value e X false false (v, x) ≤ mark e.y X.role x :=
  le_mark_iff.mpr (.inr ⟨_, hX, (g.entry X x v).ge⟩)

theorem mark_cases (r) (v) (x) :
    mark e.y r x ≤ -75 ∨
      ∃ X : Token, X.Valid ∧ X.role = r ∧ mark e.y r x = value e X false false (v, x) := by
  rcases le_mark_iff.mp (le_refl (mark e.y r x)) with h|⟨i, h, h'⟩
  · exact .inl h
  · let X : Token := ⟨r, i⟩
    exact .inr ⟨X, h, rfl, le_antisymm (h'.trans (g.entry X x v).le) (g.mark_ge (X:=X) h v x)⟩

theorem beta_ge (hX : X.Valid) (r : 8 < X.rank) (v) (x) :
    value e X false false (v, x) + 50 ≤ (P).beta x := by
  have h := g.mark_ge hX v x
  rw [(rank_pole X).mp r] at h
  exact add_le_add h le_rfl

theorem beta_witness (v) (h : 0 ≤ (P).beta x) :
    ∃ X : Token, X.Valid ∧ 8 < X.rank ∧
      (P).beta x = value e X false false (v, x) + 50 := by
  rcases g.mark_cases .pole v x with b|⟨X, hX, r, k⟩
  · change 0 ≤ mark e.y .pole x + 50 at h
    exfalso; kettle [b, h]
  · exact ⟨X, hX, (rank_pole X).mpr r, congrArg (· + 50) k⟩

theorem lee_full (ha : a ∈ fees) (hx : x ∈ lee e.y v 8 a)
    (k : (P).beta x ≤ 2) :
    x ∈ lee e.y v 9 a := by
  refine (g.lee_day false ..).mpr ⟨hx.1, (cost_cap e ha ..).mpr ?_⟩
  intro X hX _
  rcases le_or_gt X.rank 8 with lo|hi
  · exact (cost_cap e ha ..).mp (g.center (x := (v, x)) hx) X hX lo
  · kettle [g.beta_ge hX hi v x, ha, k]

/-! ## Layout of the polar hall -/

omit [Peaks] [Iron] [Loom] [Facia] [Press] g in
theorem band_total (b : (P).R x ∈ (P).band) : (H).R x ∈ Set.Icc 0.114 0.17 := by
  change LEstd |(H).R x - 0.116| (0.605 * ep) at b
  kettle [b, crumbs]

theorem band_shell (b : (P).R x ∈ (P).band) : srad x ∈ Set.Icc 2.99 3.01 :=
  g.shell (by kettle [band_total b])

variable [AxK.Theory]

theorem slab_eq (x : Loc) :
    x ∈ (P).slab ↔ LEstd |(H).R x - 0.116| (0.605 * ep) ∧ capped (u x) 0.4 := by
  refine and_congr_right (fun b => ?_)
  rw [polar_level (by kettle [g.band_shell b])]
  change LEstd _ (0.4 * p) ↔ _
  kettle

theorem slab_angle (hx : x ∈ (P).slab) : u x ≤ 0.41 := by
  kettle [((g.slab_eq x).mp hx).2]

theorem slab_cylinder (hx : x ∈ (P).slab) : cylrad x ≤ 0.15 := by
  have s := g.band_shell hx.1
  rw [cylindrical (by kettle [s])]
  have h : u x ∈ Set.Icc 0 0.41 := ⟨u_nonneg x, g.slab_angle hx⟩
  have p : p ∈ Set.Icc 0 0.001 := by kettle [crumbs, pp]
  kettle [h * p * s]

theorem patch_slab (ha : a ∈ fees) (hx : x ∈ lee e.y v 8 a) (hp : x ∈ patch e.y) :
    x ∈ (P).slab :=
  (g.slab_eq x).mpr (by kettle [hp.1, g.patch_site hp ha hx, epos])

theorem warm_patch (ha : a ∈ fees) (hx : x ∈ lee e.y v 9 a) :
    x ∉ patch e.y := by
  intro hp
  have all := (cost_cap e ha ..).mp (g.center (x := (v, x)) hx)
  have hx8 : x ∈ lee e.y v 8 a :=
    (g.lee_day false ..).mpr ⟨hx.1, (cost_cap e ha ..).mpr
      (fun X h r => all X h (r.trans (by decide)))⟩
  have f := cut_flat_polar (x := x)
    (by kettle [g.patch_area hp]) (by kettle [g.patch_site hp ha hx8])
  have roof : Zinc.roof H x := by
    kettle [hp.1, f, g.patch_gap hp, g.dust (s 271.7), crumbs]
  obtain ⟨X, hX, k, -⟩ := g.roof (x := (v, x)) roof false false
  kettle [all X hX X.rank_mem.2, k, ha]

theorem waist (hx : x ∈ lee e.y v 9 10) (hs : x ∈ (P).slab) :
    (P).δ ≤ |(P).R x - (P).j| := by
  by_contra! hn
  apply g.warm_patch (by kettle) hx
  constructor
  · change |(H).R x - (0.116 - p ^ 10)| < mon (s 301) at hn
    have h : High 0 (mon (s 301)) := (ExactPrice.mon _).price.high (by eprice [])
    kettle [hn, h, crumbs]
  · have s : 0 < srad x := by kettle [g.band_shell hs.1]
    kettle (units := [pp, s]) [cylindrical s, g.slab_angle hs]

theorem public_hall (v : K) (ha : a ∈ fees) :
    (P).slab ∩ lee e.y v 8 a = (P).hall a := by
  ext x
  refine and_congr_right (fun hs => ?_)
  change x ∈ lee (e.day false) _ _ _ ↔ LEstd (mark e.y .wall x) _
  rw [g.lee_day, cost_cap e ha]
  constructor
  · rintro ⟨-, all⟩
    rcases g.mark_cases .wall v x with k | ⟨X, hX, r, k⟩
    · kettle [ha, k]
    · kettle [all X hX ((rank_wall X).mpr r).le, k]
  · intro k
    refine ⟨(g.far_free (g.high_free (by kettle [band_total hs.1]))).le, ?_⟩
    intro X hX r
    rcases r.eq_or_lt with w|w
    · have h := g.mark_ge hX v x
      rw [(rank_wall X).mp w] at h
      kettle [k, h]
    · by_contra hn
      have h := g.inland hX (by omega) (v, x) ⟨false, .inr (by kettle [ha, hn])⟩
      kettle [h, g.slab_angle hs]

theorem hall_warm : Disjoint ((P).hall 17 ∩ (P).cold 0.39) (patch e.y) := by
  have a : (17:ℝ) ∈ fees := by kettle
  rw [← g.public_hall 0 a]
  exact Set.disjoint_left.mpr fun x hx => g.warm_patch a
    (g.lee_full a hx.1.2 (by kettle [hx.2.2]))

theorem tip (v) (hx : x ∈ Pairs.tip P) : 19 ≤ (e.y.atlas v).through 8 x := by
  obtain ⟨⟨r, u⟩, l⟩ := hx
  change LEstd |(H).R x - 0.116| (0.18 * ep) at r
  change LEstd _ (0.66 * p) at u
  change LEstd (0.644 * p) _ at l
  have s := g.shell (x := x) (by kettle [r, crumbs])
  rw [← u_mul (by kettle [s])] at u l
  obtain ⟨X, hX, h, k⟩ := g.salt (v, x)
    (by kettle (units := [pp]) [Grain.pos, u, l]) (by kettle [r, Grain.ep_pos])
  have c : 19 ≤ cost e 8 false false (v, x) :=
    le_through_iff.mpr ⟨by kettle, .inr ⟨X, hX, ((rank_wall X).mpr h).le, k⟩⟩
  rw [← g.through] at c
  exact c

/-! ## The cold region -/

theorem polar_slab (hx : x ∈ (P).slab) : Zinc.polar x := by
  change |srad x - 3| ≤ _ ∧ _
  kettle [g.band_shell hx.1, g.slab_angle hx]

theorem contained (ha : a ∈ fees) (hx : x ∈ lee e.y v 8 a)
    (hX : X.Valid) (r : 8 < X.rank) (wet : Wet e X (v, x)) :
    x ∈ (P).slab := by
  obtain ⟨u, d⟩ := (g.pole hX (by omega)).2 _ wet
  have s := g.salted ha hx u (by kettle [d, epos])
  exact (g.slab_eq x).mpr (by kettle [s, d, epos])

theorem slab_warm (ha : a ∈ fees) (hx : x ∈ lee e.y v 8 a)
    (h : 0 ≤ (P).beta x) :
    x ∈ (P).slab := by
  obtain ⟨X, hX, r, k⟩ := g.beta_witness v h
  exact g.contained ha hx hX r ⟨false, .inr (by kettle [h, k])⟩

variable {t : ℝ} (ha : a ∈ fees) (ht : t ∈ Set.Icc 0.33 0.39)

include ha ht in
theorem cold :
    x ∈ refuge e.y (P) v a t ↔ x ∈ lee e.y v 8 a ∧ capped ((P).beta x) t := by
  refine and_congr_right (fun hx => ?_)
  change (x ∉ (P).slab ∨ x ∈ (P).slab ∧ LEstd _ _) ↔ _
  by_cases hs : x ∈ (P).slab
  · simp only [hs, true_and, not_true_eq_false, false_or]
    kettle
  · have k : ¬0 ≤ (P).beta x := fun k => hs (g.slab_warm ha hx k)
    exact iff_of_true (.inl hs) (by kettle [k, ht])

include ha ht in
theorem refuge_pad (sealed : Sealed e) (v) :
    pad e.y (refuge e.y P v a t) := by
  intro x hx y hy
  rw [g.cold ha ht] at hx ⊢
  have hy' := sealed.lee_pad v (k:=8) (by decide) ha x hx.1 hy
  refine ⟨hy', ?_⟩
  by_contra hn
  have sy := g.slab_warm ha hy' (by kettle [hn, ht])
  have margin := (g.early g.age).2.2.2
  have d := High.mono hy (show (s 301 : ℝ) ≤ _ from by eprice [margin])
  have r : High (s 301) ((H).R y - (H).R x) :=
    g.R_high g.age (High.mono hy (by eprice [margin]))
  have l : (0:ℝ) ≤ s 301 := by eprice []
  have u := u_high (x:=y) (y:=x) (by rw [← neg_sub]; exact (d.mono l).neg)
    (by kettle [g.band_shell sy.1])
  have sx : x ∈ (P).slab :=
    (g.slab_eq x).mpr (by kettle [(g.slab_eq y).mp sy, r.mono l, u])
  kettle [hn, hx.2, g.haze.fade sx sy d r]

include ha in
theorem contact (hx : x ∈ lee e.y v 8 a)
    (k : (P).beta x ≤ 2) (slab : x ∈ (P).slab) :
    Anchor e (long 9 (v, x)) := by
  apply g.anchor
  · exact {
      rank := by change 9 ∈ Set.Icc (3:ℤ) 9; constructor <;> decide
      far := .inl hx.1
      high := fun _ => .inr ⟨show (8:ℤ) ≤ 9 from by decide, g.polar_slab slab⟩
      wide := by intro h; cases h }
  · change capped (cost e 9 false false (v, x)) _
    kettle [ha, g.center (x:=(v, x)) (g.lee_full ha hx k)]

omit [AxK.Theory] in
theorem valuation {q} (due : Due e q Y) {z} (hz : z ∈ nudge H q) :
    let r := reply e Y q
    value e Y false false z = min 30 (max (-70) (r.D false z / r.E false z - 50)) := by
  obtain ⟨_, k⟩ := ((g.slot due.valid).current due).value false false (by intro h; cases h) hz
  exact k mem_disc_self

include ha in
theorem polar_spent (hx : x ∈ lee e.y v 8 a) (k : (P).beta x ≤ 2)
    (hX : X.Valid) (r : 8 < X.rank) :
    ¬ (Iron.get e X).flag false (v, x) := by
  intro f
  have an := g.contact ha hx k (g.contained ha hx hX r ⟨false, .inl f⟩)
  have h : (v, x) ∈ nudge H (long 9 (v, x)) := .inl rfl
  have due : Due e (long 9 (v, x)) X :=
    ⟨hX, X.rank_mem.2, an, (v, x), h, false, .inr (.inr f)⟩
  kettle (units := [((g.slot hX).current due).pos false h])
    [g.valuation due h, (g.slot hX).flag due h f, k, g.beta_ge hX r v x]

include ha ht in
theorem refuge_expires (v) :
    expires e.y v 9 (refuge e.y P v a t) := by
  intro x hx h
  obtain ⟨low, k⟩ := (g.cold ha ht).mp hx
  obtain ⟨X, r, hX, f⟩ := g.live (d:=false) h
  apply g.polar_spent ha low (by kettle [k, ht]) hX _ f
  unfold Token.rank
  rw [r]
  decide

/-! ## Last contact -/

variable [ArcTheory] [GenericTheory]

include ha in
/-- Strict increase somewhere ahead on the walk if crossing the
cold boundary (or many other beta levels). -/
theorem warming {w : Walk} (m : Sleet e X w) (day : w.day = false)
    {b} (hb : b ∈ Set.Ico 0 w.length)
    (hx : w.run b ∈ lee e.y w.v 8 a)
    (k : (P).beta (w.run b) ∈ Set.Icc 0 2) :
    ∃ s ∈ Set.Ioc b w.length, (P).beta (w.run b) < (P).beta (w.run s) := by
  obtain ⟨Y, hY, r, eq⟩ := g.beta_witness w.v k.1
  change _ = value e Y false false (w.trace b) + 50 at eq
  let q := long 9 (w.trace b)
  have here : w.trace b ∈ nudge H q := .inl rfl
  have an : Anchor e q := g.contact ha hx k.2 (g.slab_warm ha hx k.1)
  have span : b ∈ w.span := ⟨hb.1, hb.2.le⟩
  have f := m.flag b span
  rw [day] at f
  have ne : X ≠ Y := by
    rintro rfl
    exact g.polar_spent ha hx k.2 hY r f
  have dueX : Due e q X :=
    ⟨m.step.valid, X.rank_mem.2, an, w.trace b, here, false, .inr (.inr f)⟩
  have dueY : Due e q Y :=
    ⟨hY, Y.rank_mem.2, an, w.trace b, here, false,
      .inl ⟨false, (by intro h; cases h), by kettle [k, eq]⟩⟩
  have on : On e X w q b :=
    ⟨an, dueX.rank, rfl, .inl m.swing, (by intro h; cases h), rfl, span⟩
  obtain ⟨_, _, ha', tan⟩ := (g.walks m).tangent on
  rw [ha' rfl, one_smul] at tan
  have role := (rank_pole Y).mp r
  have cross := (g.pair m.step.valid hY ne).cross dueX dueY
  have cur := (g.slot hY).current dueY

  -- Test the polar depth difference at level equal to beta.
  let α := (P).beta (w.run b)
  have hh : α ∈ heights := by unfold α; kettle [k]
  have pos := cross.strict false (fun _ => by rw [role]; decide) tan hh
  let Z := (reply e Y q).Z false α
  have hol : HolAt Z (w.trace b) :=
    (cur.depth false here).sub ((HolAt.const α).mul (cur.retreat false here))
  have tr := g.trace_deriv m span
  obtain ⟨s, hs, gain, near⟩ := poke hb.2 (tr.comp hol) pos tr (ADS.s 650)
  have there : w.trace s ∈ nudge H q := by
    obtain ⟨_, lt, ny⟩ := near.snd
    have cheap := (Cart.price_size.mpr ny).high lt
    refine .inr (.inl ⟨hx.1, ?_⟩)
    change Cart.size (w.trace s - w.trace b).2 ≤ _
    kettle [cheap.abs_lt (g.stamp g.age (ADS.s 650)).low, g.dust (ADS.s 650)]
  have zero : Z (w.trace b) = 0 := by
    unfold Z Reply.Z α
    kettle (units := [cur.pos false here]) [g.valuation dueY here, eq, k]
  rw [zero] at gain
  unfold Z Reply.Z α at gain
  refine ⟨s, hs, lt_of_lt_of_le ?_ (g.beta_ge hY r w.v _)⟩
  change _ < value e Y false false (w.trace s) + 50
  kettle (units := [cur.pos false there]) [g.valuation dueY there, k, gain]

variable [IntegrationTheory]

include ha ht in
theorem refuge_secure (v j) :
    secure e.y v j (refuge e.y P v a t) := by
  intro x y h
  obtain rfl|⟨X, w, rfl, m, day, rfl, rfl, rfl⟩ := g.sway (d:=false) h
  · exact id
  rw [g.cold ha ht, g.cold ha ht]
  rintro ⟨hx, k⟩
  refine ⟨g.earlier m ha (by decide) hx m.left, ?_⟩
  by_contra hn
  have l : LiftsOn (fun b => (P).beta (w.run b)) w.span :=
    LiftsOn.comp g.haze.lifts (g.walks m).regular (by intro x hx; trivial)
  obtain ⟨b, hb, fee, last⟩ := last_cap m.step.length.le l hn k
    (show t < 1 from by kettle [ht])
  obtain ⟨s, hs, h⟩ := g.warming ha m day hb
    (g.earlier m ha (by decide) hx ⟨hb.1, hb.2.le⟩) (by kettle [ht, fee])
  exact h.not_gt (last s hs)

end Pillar

/-! ## Building the pier -/

open Stage
variable [Aperture] [Vista] [Bell] [Rider] [AlmanacTables] [Desk] [Calendar]
variable [WallPier] [PolePier] [AxK.Theory] [ArcTheory] [GenericTheory] [IntegrationTheory]

theorem castPier {p : Province} {bill : Stagebill}
    (hp : p.OK) (hb : bill.OK p) (h : Birth p bill.b)
    (coins : Purse bill.coupon) (sealed : Sealed bill.coupon) :
    PierSafe bill.b (pier bill.b) := by
  have depth := PolePier.depth hp hb h
  have g : Pillar bill.coupon := by
    refine ⟨coins, h.age, fun v => ?_, depth.beta⟩
    exact congrArg₂ Ledger.mk (h.nom v) ((h.graze v).trans (h.graze 0).symm)

  have f : (17:ℝ) ∈ fees := by kettle
  change PierSafe bill.coupon.y (pier bill.coupon.y)
  exact {
    s_eq := rfl
    T_eq := rfl
    grains := ⟨rfl, rfl⟩
    delta := rfl
    region := rfl
    hall := WallPier.hall hp hb h
    depth := depth
    line := PolePier.line hp hb h
    vega := PolePier.vega hp hb h
    tip := fun v _ => g.tip v
    slab := fun hx => ⟨Pillar.band_total hx.1, g.slab_cylinder hx⟩
    protected_waist := fun _ _ => g.waist
    public_lee := fun v _ ha => g.public_hall v (by kettle [ha])
    patch_slab := fun _ _ hx => g.patch_slab f hx.1 hx.2
    patch_warm := g.hall_warm
    cleared := by
      intro v j x hx
      rw [← g.public_hall v f] at hx
      exact g.lee_clear f hx.2 false j
    refuge_safe := by
      intro v a t ha ht
      have a' : a ∈ fees := by kettle [ha]
      exact ⟨g.refuge_pad a' ht sealed v, g.refuge_secure a' ht v, g.refuge_expires a' ht v⟩ }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet
