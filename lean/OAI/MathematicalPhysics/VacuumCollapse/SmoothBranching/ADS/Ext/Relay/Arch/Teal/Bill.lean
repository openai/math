module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Teal.Matte
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Jetty.Tariff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.Currency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KTrigBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Bay.MilestoneRoad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Fountain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetLock
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Chill

/-!
# Finishing the facet and path checks

Building on `Arch.Teal.Matte`. ADS `rgeo`.

1. Contact with the bridge layer.
2. Path guarantees, cruising from toe to toe.
3. Validation: getting the required coupon geometry and
   checking against the actual pens.
4. Results, including arch funding and visa for the relay.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Teal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped ZoomCalc.KTrigBox KArith
open Ultra Set ZoomCalc AxK Geod DSL
open Stage Silo Zinc
open ZoomCalc.Cart (size)
open Room (Pin)
open scoped Matrix ZoomCalc.Fast

/-!
## The arch around the docking rail

We use the descending branch of the persistent curve, as a
graph over latitude (the hook). At beam positions approaching
from above this graph (above meaning larger R):

* We are never more than a small amount above.
* In the working range of latitudes we must be on descent, and an
  edge must be an upper edge.
* Within a thin strip the beams on this side all give us solid cover.
* The speed and direction on descent in this range give good
  crossing angles against paths heading toward larger latitudes
  (in absolute value) and smaller R.

These facts will be used to handle interactions with the
bridge layer.
-/

section Geometry

variable [Request] [Design] [Block] [Zoom]

/-! ### A coarse comparison with the hook

A beam position has R not much larger than that of a hook point of
greater or equal latitude. To see this we use rough trajectory
estimates at the two points:

* The cos comparison says the absolute value of the beam time
  cannot be much smaller than the hook time.
* So cosh at beam time cannot be much smaller either.

(The displayed trigonometry uses sum and difference, keeping small
errors rather than requiring any strict monotonicity result in K.)
-/

section
omit [Request] [Design] [Block]

private theorem cosh_sub (u t m j : K) (h : u = m+j) (k : t = m+ -j)
    (hm : m ∈ Icc (0.25 : K) 1.5) (hj : j ∈ Icc (-0.8 : K) 0.7) :
    Round.cosh u - Round.cosh t = 2 * Round.sinh m * Round.sinh j := by
  have e : ExpOK 2 := by simpa only [map_ofNat] using ExpOK.real 2
  have a : ExpOK m := e.of_le (by karith [hm.2])
  have b : ExpOK j := e.of_le (by karith [hj.2])
  have c : ExpOK (-m) := e.of_le (by karith [hm.1])
  have d : ExpOK (-j) := e.of_le (by karith [hj.1])
  rw [h, k]
  unfold Round.cosh Round.sinh
  rw [K.exp_add a b, K.exp_add a d, neg_add, neg_add, neg_neg, K.exp_add c d,
    K.exp_add c b]
  karith

private theorem compare_time {u t : K} (hu : u ∈ Icc (0.5:K) 1.4) (ht : |t| ≤ 1.571)
    (cos : crown * K.cos t - crown * K.cos u ≤ 3e-7) :
    Round.cosh u - Round.cosh t ≤ 2e-4 := by
  have e : K.cos t = K.cos |t| ∧ Round.cosh t = Round.cosh |t| := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]; exact ⟨rfl, rfl⟩
    · rw [abs_of_nonpos h, K.cos_neg]
      constructor
      · rfl
      · unfold Round.cosh
        rw [neg_neg, add_comm]
  rw [e.1] at cos
  rw [e.2]
  obtain ⟨m, j, h, k⟩ : ∃ m j, u = m + j ∧ |t| = m + -j :=
    ⟨(u+|t|)/2, (u-|t|)/2, by karith, by karith⟩
  have m' : m ∈ Icc (0.25:K) 1.5 :=
    ⟨by karith [h, k, hu.1, abs_nonneg t], by karith [h, k, hu.2, ht]⟩
  have j' : j ∈ Icc (-0.8:K) 0.7 :=
    ⟨by karith [h, k, hu.1, ht], by karith [h, k, hu.2, abs_nonneg t]⟩
  rw [h, k, K.cos_add, K.cos_add, K.sin_neg, K.cos_neg] at cos
  have v : j < 1e-5 := by
    by_contra! hj
    have : 3e-7 < 2 * crown * K.sin m * K.sin j := by
      unfold crown pitch pitchWith
      ktrigbox [m', And.intro hj j'.2]
    karith [cos, this]
  rw [cosh_sub _ _ _ _ h k m' j']
  ktrigbox [m', And.intro j'.1 v.le]

end

variable [GenericTheory]
variable {f : Forge K} {F : Frame f} {i : Beam} {x : K4} {y : K}
  {g : Background K} {a : Coord K}

theorem Frame.mid_board (F : Frame f) {t} (h : t ∈ Icc (0.5:K) 1.4) :
    t ∈ f.board := F.card_board <| F.strung.center (by teal F [h])

private theorem Frame.mid_span (F : Frame f) {t} (h : t ∈ Icc (0.5:K) 1.4) :
    t ∈ f.span := F.strung.runway_span <| F.strung.board_runway <| F.mid_board h

namespace Pose
variable (P : Pose F i g x a)
include P

theorem approx :
    |(f.folds i x).1 - crown * K.cos a.2| ≤ 2e-7 ∧
    |(f.folds i x).2 - (0.08 - 0.02989026115 * Round.cosh a.2)| ≤ 2e-7 := by
  have h : f.d ^ s 647 ≤ 1e-7 := by teal F
  have tri {p q r : K} (s' : |p-q| ≤ f.d ^ s 647) (u : |q-r| ≤ 1e-7) :
      |p-r| ≤ 2e-7 := (abs_sub_le _ q _).trans (by karith [s'.trans h, u])
  obtain ⟨y, r⟩ := splitSpot P.merid.2.1
  exact ⟨tri y P.needle.y, tri r P.needle.r⟩

theorem hook_le (hy : y ∈ Icc (0.30:K) 0.98) (h : (f.folds i x).1 ≤ K.sin y) :
    (f.folds i x).2 - f.hook y < 1e-5 := by
  obtain ⟨u, hu, e, -⟩ := F.strung.hook.curve hy
  have trace := F.strung.path u (F.mid_span hu)
  have Y : f.Y f.core u = K.sin y := congrArg Prod.fst e
  have R : f.R f.core u = f.hook y := congrArg Prod.snd e
  have t : Round.cosh u - Round.cosh a.2 ≤ 2e-4 :=
    compare_time hu P.needle.time (by
      karith [h, Y, (abs_le.mp trace.y).2, (abs_le.mp P.approx.1).1])
  karith [R, t, (abs_le.mp trace.r).1, (abs_le.mp P.approx.2).2]

end Pose

/-! ### In front of the rail -/

/-- In the working range of latitudes and no lower than the hook. -/
structure Quay (f : Forge K) (i : Beam) (x : K4) (y : K) : Prop where
  lat : (f.folds i x).1 = K.sin y
  range : y ∈ Icc 0.38 0.93
  front : 0 ≤ (f.folds i x).2 - f.hook y

omit [GenericTheory] [Request] [Design] [Block] in
theorem Quay.range_hook (Y : Quay f i x y) : y ∈ Icc (0.30:K) 0.98 :=
  ⟨by karith [Y.range.1], by karith [Y.range.2]⟩

namespace Pose
variable (P : Pose F i g x a) (Y : Quay f i x y)
include P Y

private theorem compare_gap :
    0 ≤ a.2 ∧
    |(f.folds i x).2 - f.hook y - a.1 2 * Round.sinh a.2| ≤
      1e-4 * |a.1 2| + 101*f.δ := by
  obtain ⟨L, R⟩ := splitSpot P.merid.2.1
  rw [Y.lat, abs_sub_comm] at L
  obtain ⟨d, u⟩ := F.strung.hook.compare i.copy Y.range_hook P.breadth P.span
    (L.trans (by teal F))
  have t : 0 ≤ a.2 := by
    by_contra! n
    have h : f.d ^ s 647 < f.d ^ s 611 := by teal F
    karith [h, Y.front, u n.le, (abs_le.mp R).2]
  refine ⟨t, ?_⟩
  have h := abs_le.mp (d t)
  have r := abs_le.mp (R.trans (by teal F : _ ≤ f.δ))
  exact abs_le.mpr ⟨by karith [h.1, r.1], by karith [h.2, r.2]⟩

private theorem latitude : |K.sin y - crown * K.cos a.2| ≤ 2e-7 :=
  Y.lat ▸ P.approx.1

theorem descend : a.2 ∈ Icc (0.60:K) 1.21 := by
  have h := abs_le.mp (P.latitude Y)
  constructor
  · by_contra! n
    exact h.1.not_gt (by
      unfold crown pitch pitchWith
      ktrigbox [Y.range, And.intro (P.compare_gap Y).1 n.le])
  · by_contra! n
    exact h.2.not_gt (by
      unfold crown pitch pitchWith
      ktrigbox [Y.range, And.intro n.le (abs_le.mp P.needle.time).2])

theorem descend_board : a.2 ∈ f.board :=
  F.mid_board (by teal F [P.descend Y])

theorem gap :
    -(202*f.δ) ≤ a.1 2 ∧ a.1 2 ≤ 2*((f.folds i x).2 - f.hook y + 101*f.δ) := by
  have s : (0.6:K) ≤ Round.sinh a.2 := by
    ktrigbox [P.descend Y]
  have h := abs_le.mp (P.compare_gap Y).2
  have d : 0 ≤ f.δ := by teal F
  rcases le_total 0 (a.1 2) with r|r
  · rw [abs_of_nonneg r] at h
    exact ⟨by karith [d, r], by karith [h.1, r, s * r]⟩
  · rw [abs_of_nonpos r] at h
    exact ⟨by karith [h.2, r, s * r, Y.front], by karith [d, r, Y.front]⟩

end Pose

namespace Edge
variable (P : Edge F i g x a) (Y : Quay f i x y)
include P Y

theorem top : 0 ≤ a.1 2 := by
  by_contra! h
  exact (show -0.99*f.w < -(202*f.δ) by teal F).not_ge
    ((P.gap Y).1.trans (P.lower_far h.le))

variable (prio : Period f i a)
include prio

private theorem not_a : i.copy ≠ .a := fun k =>
  (show f.tip < 0.60 by teal F).not_ge ((P.descend Y).1.trans (prio.morning k (P.top Y)))

theorem upper_copy (high : 0.918 ≤ y) : i.copy = .d := by
  cases k : i.copy
  · exact (P.not_a Y prio k).elim
  · rfl
  · exfalso
    exact (abs_le.mp (P.latitude Y)).2.not_gt (by
      unfold crown pitch pitchWith
      ktrigbox [And.intro high Y.range.2, And.intro (prio.evening k) (P.descend Y).2])

theorem lower_copy (low : y ≤ 0.42) : i.copy = .e := by
  cases k : i.copy
  · exact (P.not_a Y prio k).elim
  · exfalso
    exact (abs_le.mp (P.latitude Y)).1.not_gt (by
      unfold crown pitch pitchWith
      ktrigbox [And.intro Y.range.1 low, And.intro (P.descend Y).1 (prio.noon k)])
  · rfl

end Edge

/-! ### Burial in the thin strip -/

theorem Frame.harbour (F : Frame f) (hg : f.Season F.C F.E g)
    (Y : Quay f i x y) (thin : (f.folds i x).2 - f.hook y ≤ 1e4*f.δ) :
    margin f ≤ f.dust i g x := by
  obtain ⟨t, ht, e, -⟩ := F.strung.hook.curve Y.range_hook
  have near : size (f.lineSpot i.copy 0 t - f.folds i x) ≤ f.d ^ s 619 := by
    have n := (F.strung.needle (k := i.copy) (x := 0) (by teal F) (F.mid_span ht)).offset
    rw [zero_mul, show (0, 0) = (0 : Spot K) from rfl, sub_zero] at n
    have h : size (f.spot f.core t - f.folds i x) ≤ 1e4*f.δ := by
      rw [BigZ.size_prod, Cart.size_k, Cart.size_k, max_le_iff, e]
      refine ⟨?_, (abs_sub_comm ..).trans_le ((abs_of_nonneg Y.front).trans_le thin)⟩
      rw [Prod.fst_sub, Y.lat, sub_self]
      teal F
    rw [← sub_add_sub_cancel _ (f.spot f.core t)]
    exact (Cart.size_add_le ..).trans ((add_le_add n h).trans (by teal F))
  have ap : f.apron (![0, 0, 0], t) := F.apron (F.mid_board ht)
    (show |(0:K)| ≤ _ by teal F)
  obtain ⟨a, ha, -⟩ := F.tickets.enter hg ap near
  have P : Pose F i g x a := ⟨hg, ha⟩
  have b := P.gap Y
  have paid : margin f ≤ f.border i (a.1 2) := by
    unfold Forge.border
    teal F [b, thin, F.strung.bottom i.copy]
  rw [P.dust_eq (P.descend_board Y) (.inr ((show -f.w ≤ margin f by teal F).trans paid))]
  exact paid

/-! ### Speeds and incidence -/

omit [GenericTheory] in
theorem Pose.steep (P : Pose F i g x a) (ht : a.2 ∈ Icc (0.59:K) 1.22) :
    (vel f i a).1 ∈ Icc (-2) (-0.5) ∧
    (vel f i a).2 ∈ Icc (-0.1) (-0.01) := by
  change f.Y' _ _ ∈ _ ∧ f.R' _ _ ∈ _
  have y : crown * K.sin a.2 ∈ Icc (0.51:K) 1.1 := by
    unfold crown pitch pitchWith
    ktrigbox [ht]
  have r : Round.sinh a.2 ∈ Icc (0.5:K) 2 := by ktrigbox [ht]
  obtain ⟨l, h⟩ := abs_le.mp P.needle.y'
  obtain ⟨u, v⟩ := abs_le.mp P.needle.r'
  exact ⟨⟨by karith [l, y.2], by karith [h, y.1]⟩, ⟨by karith [u, r.2], by karith [v, r.1]⟩⟩

namespace Edge
variable (P : Edge F i g x a)
  {τ : K4} {z r : K}
  (proj : difZ (f.folds i) x τ = (z, r))
include P proj

/-- Heading toward greater latitudes and smaller R encounters the
beam with positive slope. We only need a time bound here (will
allow some displacement from a point on the front). -/
theorem incidence [ArcTheory] (hol : HolAt (f.dust i g) x)
    (face : 0 ≤ a.1 2) (ht : a.2 ∈ Icc (0.59:K) 1.22)
    (speed : 0.0001 ≤ z) (bound : size τ ≤ 1e4*z) (neg : r ≤ 0) :
    f.d ^ s 625 ≤ difZ (f.dust i g) x τ := by
  let l := (100*z)⁻¹
  have pl : l ∈ Ioc (0:K) 100 :=
    ⟨inv_pos.mpr (by karith [speed]), by unfold l; teal F [speed]⟩
  have norm : l * z = 0.01 := by
    unfold l
    rw [inv_mul_eq_div, div_eq_iff (by teal F [speed])]
    karith
  have small : size (l • τ) ≤ 100 := by
    rw [Cart.size_smul, abs_of_pos pl.1]
    karith [pl.1 * bound, norm]
  have angle : Forge.cross (vel f i a) (difZ (f.folds i) x (l • τ)) ≤ -(f.d ^ s 623) := by
    rw [P.merid.1.difZ_dir_smul, proj]
    change _ * (l*z) - _ * (l*r) ≤ _
    rw [norm]
    teal F [P.steep ht, pl, neg]
  have h := P.inward_upper small face angle
  rw [hol.difZ_dir_smul, smul_eq_mul] at h
  exact (mul_le_mul_iff_right₀ pl.1).mp (le_trans (by teal F [pl]) h)

end Edge
end Geometry

/-! ## Contact with the bridge

Now use the preceding estimates to give acquisition and crossing
guarantees. We continue to use the coupon language for this. See
`Bridge.Milestone` for the tests.
-/

section Contact

variable [Request] [Design] [Forecast] [Block] [Zoom]

open Bridge (dock rail stripe)
open Bridge.Bay

variable {i : Beam} {c : Coupon} {x : K4}

/-! ### Coordinates in the bridge convention -/

section
omit [Request] [Design] [Forecast] [Block]

private theorem y_nonneg (x : K4) : 0 ≤ y x :=
  (Bridge.crownYK_bounds _).1

private theorem quarter {t : K} (h : t ∈ Icc (0:K) 1) :
    t ∈ Icc (-(K.pi/2)) (K.pi/2) := by
  ktrigbox [h]

private theorem z_eq (h : y x ≤ 0.93) : z x = (y x).sin := by
  let cap := K.sin 0.96
  have e : (y x).sin = min cap (z x) := K.sin_arcsin (abs_le.mpr
    ⟨le_min (by ktrigbox) (le_trans (by karith) (abs_nonneg _)),
      le_trans (min_le_left ..) (by ktrigbox)⟩)
  have lt : (y x).sin < cap :=
    K.strictMonoOn_sin (quarter ⟨y_nonneg x, by karith [h]⟩)
      (quarter ⟨by karith, by karith⟩) (by karith [h])
  rcases min_choice cap (z x) with m | m
  · exact (lt.ne (e.trans m)).elim
  · exact (e.trans m).symm

private theorem orient (r : 2 ≤ srad x) (h : i.south = south x) :
    sign i * lat x = z x := by
  rw [lat_eq r, sign, h, south, z]
  simp only [decide_eq_true_eq]
  split
  · rename_i hx
    rw [abs_of_neg hx, neg_one_mul]
  · rename_i hx
    rw [abs_of_nonneg (le_of_not_gt hx), one_mul]

open Filter in
private theorem positive [ArcTheory] {f : K4 → K} (h : HolAt f x) (hx : 0 < f x) :
    ∀ᶠ y in nhdsZ x, 0 < f y := by
  obtain ⟨p, hp⟩ := exists_low hx.ne'
  filter_upwards [h.contAtZ.tendsto.eventually (eventually_high_nhdsZ p)] with y hy
  karith [(abs_lt.mp ((abs_of_pos hx) ▸ hy.abs_lt hp)).1]

end

namespace Exhibit
variable (H : Exhibit c)
include H
section
variable {g : Background K} {a : Coord K}

theorem large (P : Pose H.toFrame i g x a) : 2 ≤ srad x := by
  karith [(abs_le.mp P.radius).1]

theorem y_pos (P : Pose H.toFrame i g x a) : 0 < sign i * lat x := by
  rw [Arch.lat, ← mul_div_assoc]
  exact div_pos (H.place P).side (by karith [H.large P])

theorem side (P : Pose H.toFrame i g x a) : i.south = south x := by
  have p := H.y_pos P
  rw [sign, lat_eq (H.large P)] at p
  rw [south]
  revert p
  cases i.south
  · exact fun h => (decide_eq_false (by karith [show 0 < 1 * Zinc.lat x from h])).symm
  · exact fun h => (decide_eq_true (by karith [show 0 < -1 * Zinc.lat x from h])).symm

end

private theorem gap_eq {x} (h : y x ≤ 0.93) (i : Beam) :
    gap c.y x = ((table c).folds i x).2 - (table c).hook (max 0.32 (y x)) := by
  rw [H.folds, gap, dock, rail, abs_of_nonneg (y_nonneg x),
    min_eq_right (by karith [h]), show shadowCard c.y.print = _ from H.card false]
  rfl

theorem gap_front (h : Front c.y x) (i : Beam) :
    gap c.y x = ((table c).folds i x).2 - (table c).hook (y x) := by
  rw [H.gap_eq h.latitude.2 i, max_eq_right (by karith [h.latitude.1])]

theorem quay (h : Front c.y x) (s : i.south = south x) :
    Quay (table c) i x (y x) := by
  refine ⟨?_, h.latitude, (H.gap_front h i) ▸ h.gap⟩
  have hx : 0 ≤ (srad x - 3) / (table c).S :=
    le_trans (by karith) h.radius.1
  rw [le_div_iff₀ (by teal H.toFrame [H.scale_S])] at hx
  rw [H.folds, orient (by karith [hx]) s, z_eq h.latitude.2]

theorem anchor (h : Front c.y x) (close : gap c.y x ≤ 1e4 * stripe c.y.hall)
    (s : i.south = south x) (d v) [GenericTheory] :
    margin (table c) ≤ stamp c i d (v, x) :=
  H.harbour (H.season d v) (H.quay h s) ((H.gap_front h i) ▸ close)

variable {d : Bool} {p : Pin} {a : Coord K}
variable [GenericTheory]

theorem not_leeward (P : H.Read i d p a) : ¬ Leeward c.y p.2 := by
  intro h
  have y0 := y_nonneg p.2
  have range : max 0.32 (y p.2) ∈ Icc (0.30:K) 0.98 := by
    teal H.toFrame [y0, h.latitude]
  apply h.gap.not_gt
  rw [H.gap_eq h.latitude i]
  apply P.hook_le range
  rw [H.folds, orient (H.large P) (H.side P), z_eq h.latitude]
  exact K.strictMonoOn_sin.monotoneOn
    (quarter ⟨y0, by karith [h.latitude]⟩)
    (quarter ⟨by karith [range.1], by karith [range.2]⟩) (le_max_right ..)

variable [ArcTheory]

omit [GenericTheory] in
theorem dif_merid (P : H.Read i d p a) (u : K4) :
    difZ ((table c).folds i) p.2 u = (dz p.2 u, dR c.y.hall p.2 u) := by
  have m := P.merid.1
  have e : (table c).folds i =ᶠ[nhdsZ p.2] fun x => (z x, c.y.hall.R x) := by
    have pos := positive m.fst (by rw [H.folds]; exact H.y_pos P)
    have rad := positive m.snd (by rw [H.folds]; exact lt_of_lt_of_le (by karith) (H.R_band P).1)
    filter_upwards [pos, rad] with x hx rx
    rw [H.folds] at hx rx ⊢
    change 0 < (srad x - 3) / (table c).S at rx
    rw [lt_div_iff₀ (by teal H.toFrame [H.scale_S])] at rx
    have k := abs_of_pos (show 0 < sign i * lat x from hx)
    rw [← k, abs_mul, abs_sign, one_mul, lat_eq (by karith [rx])]
    rfl
  have h := (m.hasDifZ u).congr e
  exact Prod.ext h.fst.difZ.symm h.snd.difZ.symm

/-- Crossing into the edge. -/
theorem incident (E : Edge H.toFrame i ((c.day d).nom p.1) p.2 a)
    (face : 0 ≤ a.1 2) (t : a.2 ∈ Icc (0.59:K) 1.22)
    {u : K4} (r : Rush c.y.hall p.2 u) :
    threshold c.y.hall ≤ difZ ((table c).dust i ((c.day d).nom p.1)) p.2 u :=
  E.incidence (H.dif_merid E.toPose u) (H.hol_dust i d p) face t r.north r.size
    (by karith [r.slope.2, r.north])

end Exhibit

/-! ### Early marker for contact with copy D -/

/-- The indicated beam on a given side. -/
abbrev marker (e : Bool) : Beam := ⟨.d, e⟩

namespace Exhibit
variable (H : Exhibit c)
include H

theorem dust_eq (d e) : dust (c.day d) e = stamp c (marker e) d := by
  funext x
  rw [dust, H.card]
  rfl

variable [GenericTheory] [ArcTheory]

theorem rising : Rising c.y := by
  intro p h _
  let i := marker (south p.2)
  have eq : dust c.y (south p.2) = stamp c i false := H.dust_eq false _
  constructor
  · intro far
    rw [eq]
    by_contra! gt
    obtain ⟨a, P⟩ := H.read_stamp ((neg_nonpos.mpr H.strung.w_pos.le).trans gt.le)
    exact H.not_leeward P ⟨h.radius, h.latitude.2, far⟩
  · intro close
    rw [eq]
    exact le_trans (show 100 * fee c false ≤ margin (table c) by
      teal H.toFrame [H.price false]) (H.anchor h close rfl false p.1)
  · intro k u rush
    rw [eq, H.stamp_dif]
    rw [dustLevel, eq] at k
    have price := H.price false
    have lo : 23 * fee c false ≤ _ := (le_div_iff₀ price.1).mp k.1
    have hi := (div_le_iff₀ price.1).mp k.2
    obtain ⟨a, P⟩ := H.read_stamp (le_trans (by teal H.toFrame [price]) lo)
    have Y := H.quay h (H.side P)
    have E : Edge H.toFrame i _ p.2 a :=
      ⟨P, P.descend_board Y,
        show |stamp c i false p| ≤ _ by teal H.toFrame [price, lo, hi]⟩
    exact lt_of_lt_of_le (show 0 < (table c).d ^ s 625 by teal H.toFrame)
      (H.incident E (E.top Y) (by teal H.toFrame [P.descend Y]) rush)

end Exhibit

/-! ### Paying for contact -/

omit [Request] [Design] [Forecast] [Block] [Zoom] in
theorem dustToken_eq (e : Bool) : dustToken e = token (marker e) := by
  cases e <;> rfl

namespace Backdrop

variable [Grain] [Peaks] [PiecerAll] [Iron] [Fit] [Scheme] [GenericTheory] [ArcTheory]
variable (H : Backdrop c) {q : Query} (D : Due c q (token i)) (h : Front c.y q.x.2)
include H D h

/-- Our own speeds at a potential contact. -/
theorem beat (u : K4) (t : u ∈ (reply c (token i) q).test) :
    Beat c.y.hall q.x.2 u := by
  rw [reply_eq] at t
  obtain ⟨d, a, n, p, m⟩ := t
  have P : H.Read i d q.x a := ⟨H.season .., p⟩
  have Y := H.quay h (H.side P)
  have time := P.descend Y
  have steep := P.steep (by teal H.toFrame [time])
  have E := H.due_edge D P
  have range := m.range
  have nn : n ≠ 0 := abs_pos.mp (by teal H.toFrame [range])
  have speed {v k : K} (err : |v - n*k| ≤ (table c).d ^ s 627) :
      ∃ z, v = n*z ∧ |z-k| ≤ 0.001 := by
    refine ⟨v/n, (mul_div_cancel₀ v nn).symm, ?_⟩
    rw [div_sub' nn, abs_div]
    teal H.toFrame [range, err]
  have near := m.near
  rw [H.dif_merid P] at near
  obtain ⟨z, ez, tz⟩ := speed (splitSpot near).1
  obtain ⟨r, er, tr⟩ := speed (splitSpot near).2
  dsimp only at ez er
  have zn : z < 0 := by teal H.toFrame [steep, tz]
  constructor
  · rw [ez, abs_mul]
    change (table c).d ^ s 625 ≤ _
    teal H.toFrame [steep, tz, range]
  · intro low
    rw [ez]
    refine mul_pos_of_neg_of_neg (m.backward ?_) zn
    rw [E.lower_copy Y (H.period D P) low, Copy.hinge]
    karith [time.2]
  · intro high
    rw [ez]
    refine mul_neg_of_pos_of_neg (m.forward ?_) zn
    rw [E.upper_copy Y (H.period D P) high, Copy.hinge]
    karith [time.1]
  · rw [ez, abs_mul, mul_left_comm]
    refine m.speed.trans ?_
    rw [mul_comm 20]
    exact mul_le_mul_of_nonneg_left (by teal H.toFrame [steep, tz]) (abs_nonneg _)
  · rw [ez, er, mul_div_mul_left ..]
    · teal H.toFrame [steep, tz, tr]
    · exact nn

/-- Positive slope throughout the box, using rush at its
point of evaluation. Our read there is still on the upper edge,
and still on steep descent. -/
theorem strike (p : Pin) (hp : p ∈ box c.y.hall q) (u : K4)
    (r : Rush c.y.hall p.2 u) (d α) :
    threshold c.y.hall ≤ (reply c (token i) q).slope d α p u := by
  obtain ⟨a, P⟩ := H.due_read D d
  obtain ⟨b, E, near⟩ := H.edge_box D P hp
  have Y := H.quay h (H.side P)
  rw [reply_eq, H.slope]
  apply H.incident E _ _ r
  · have z := H.due_edge D P
    have close : |a.1 2 - b.1 2| ≤ (table c).d ^ s 649 :=
      (BigZ.abs_apply_le_size (a-b).1 2).trans ((BigZ.size_fst_le (a-b)).trans near)
    rw [abs_sub_comm] at close
    teal H.toFrame [close, z.upper_far (z.top Y)]
  · have close : |a.2 - b.2| ≤ (table c).d ^ s 649 :=
      (Cart.size_k _).symm.le.trans ((BigZ.size_snd_le (a-b)).trans near)
    rw [abs_sub_comm] at close
    teal H.toFrame [close, P.descend Y]

theorem chord : Chord c q (token i) where
  low := H.due_low D
  edge high := by
    obtain ⟨a, P⟩ := H.due_read D false
    have d := (H.due_edge D P).upper_copy (H.quay h (H.side P)) (H.period D P) high
    rw [reply_eq, dustToken_eq, ← H.side P]
    exact ⟨congrArg token (by unfold marker; rw [← d]), rfl⟩
  rush u r d α _ := H.strike D h _ (H.center q) u r d α
  corner _ p hp u r d α _ :=
    le_trans (show (table c).d ^ s 655 ≤ (table c).d ^ s 625 by teal H.toFrame)
      (H.strike D h p hp u r d α)
  beat _ := H.beat D h

omit D h

theorem anchorage : Anchorage c where
  valid e := by rw [dustToken_eq]; exact token_valid _
  dust e d x := by
    rw [dustToken_eq, H.value_eq, H.dust_eq]
    rfl
  reach {p} f close d w := by
    refine ⟨token (marker (south p.2)), rfl, token_valid _, ?_⟩
    rw [H.le_value (by karith) (by karith)]
    exact le_trans (by teal H.toFrame [H.price d]) (H.anchor f close rfl d p.1)
  keep {q} a k f close :=
    a.void (token_valid (marker (south q.x.2))) k
      (solid_iff.mpr (H.anchor f close rfl false q.x.1))
  due due r := by
    obtain ⟨i, rfl⟩ := token_of r due.valid
    obtain ⟨a, P⟩ := H.due_read due false
    exact ⟨H.not_leeward P, H.chord due⟩

end Backdrop
end Contact

/-!
## Travel along an arch

Here we check the geometric facts about continuing a pose along
its orbit that let us use the path criteria in `Basin`.

* Cruising bounds: fast latitude speed near each hot cap.
* A priority overlap between slots, under the clearance test against
  even earlier priorities, can follow the forward
  branch of the earlier slot: at equal-score contact we have the
  good crossing.
* To route to waste, a full orbit reaches each toe (wet).
-/

section Orbit

variable [Request] [Design] [Forecast] [Block] [Zoom]

/-! ### Cruising -/

open Canals
open Green (card)

variable {c : Coupon} {i : Beam} {x : Pin} {a : Coord K}

/-- A pose with usable clearance that stays in the cruise time interval. -/
structure Boarding (H : Exhibit c) (i : Beam) (x : Pin) (a : Coord K) : Prop
    extends Pose H.toFrame i ((c.day false).nom x.1) x.2 a where
  paid : 0 ≤ stamp c i false x
  time : a.2 ∈ card (table c) 1

theorem Exhibit.board (H : Exhibit c) (dry : ¬ Splash c x.2)
    (paid : 0 ≤ stamp c i false x) : ∃ a, Boarding H i x a := by
  obtain ⟨a, P⟩ := H.read_stamp ((neg_nonpos.mpr H.strung.w_pos.le).trans paid)
  exact ⟨a, P, paid, H.time_of_dry P dry⟩

variable {H : Exhibit c}

namespace Boarding
variable (P : Boarding H i x a)

/-- Cruise the line of the boarded pose. -/
def ship (_P : Boarding H i x a) (t : K) : K4 :=
  (table c).lineAt i ((c.day false).nom x.1) (a.1, t)

theorem embark : P.ship a.2 = x.2 := P.reads.2

include P

theorem dust : -(table c).w ≤ stamp c i false x :=
  (neg_nonpos.mpr H.strung.w_pos.le).trans P.paid

theorem border : (table c).border i (a.1 2) = stamp c i false x :=
  (P.dust_eq (H.card_board P.time) (.inl P.dust)).symm

variable {t u : K}

theorem follow (ht : t ∈ card (table c) 1) :
    H.Read i false (x.1, P.ship t) (a.1, t) :=
  ⟨P.season, ⟨P.runs.1, H.strung.board_runway (H.card_board ht)⟩, rfl⟩

theorem pay_eq (ht : t ∈ card (table c) 1) :
    stamp c i false (x.1, P.ship t) = stamp c i false x :=
  ((P.follow ht).dust_eq (H.card_board ht) (.inr (P.dust.trans_eq P.border.symm))).trans P.border

theorem post (m : K → K) :
    (table c).post i ((c.day false).nom x.1) m x.2 = m (a.1 2) :=
  P.plain.bill H.tiny P.reads P.dust m

theorem along (ht : t ∈ card (table c) 1) :
    Boarding H i (x.1, P.ship t) (a.1, t) :=
  ⟨P.follow ht, (P.pay_eq ht).symm ▸ P.paid, ht⟩

theorem lifts : LiftsOn P.ship (card (table c) 1) :=
  (H.line_lifts ..).comp (.pair (.const _) .id) (fun _ ht => (P.follow ht).runs)

theorem clock (ht : t ∈ card (table c) 1) : |t| ≤ 1.571 :=
  (P.follow ht).needle.time

variable [ArcTheory]

theorem deriv (ht : t ∈ card (table c) 1) :
    HasDifZ P.ship t 1 ((table c).lineVelAt i ((c.day false).nom x.1) (a.1, t)) := by
  rw [← (P.follow ht).velocity]
  have h := ((HasDifZ.const (x := t) (v := 1) a.1).pair .id).comp (P.follow ht).hol
  exact h

variable [GenericTheory]

theorem lip [IntegrationTheory] (ht : t ∈ card (table c) 1) (hu : u ∈ card (table c) 1) :
    size (P.ship t - P.ship u) ≤ 11 * |t-u| := by
  wlog h : u ≤ t generalizing t u
  · rw [← neg_sub, Cart.size_neg, abs_sub_comm]
    exact this hu ht (le_of_not_ge h)
  rcases h.eq_or_lt with rfl|h
  · simp [Cart.size_zero]
  rw [BigZ.size_pi_le_iff]
  intro j
  rw [Cart.size_k, Pi.sub_apply]
  have sub : Icc u t ⊆ card (table c) 1 := Icc_subset_Icc hu.1 ht.2
  let v z := (table c).lineVelAt i ((c.day false).nom x.1) (a.1, z)
  obtain ⟨z, hz, e⟩ := mean_valueZ (f' := fun z => v z j) h ((P.lifts.mono sub).apply j)
    (fun z hz => (P.deriv (sub (Ioo_subset_Icc_self hz))).apply j)
  have vel : size (v z) ≤ 11 := (P.follow (sub (Ioo_subset_Icc_self hz))).flight.speed
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_right ((BigZ.abs_apply_le_size _ _).trans vel) (abs_nonneg _)

/-- Folded northern latitude sine. -/
def height (t : K) := ((table c).folds i (P.ship t)).1

omit [ArcTheory] [GenericTheory] in
private theorem hot_bound (h : K) (ht : t ∈ card (table c) 1) (w : Hot h (P.ship t)) :
    |P.height t| ≤ h.sqrt := by
  unfold Hot at w
  unfold height
  rw [H.folds]
  dsimp only
  rw [abs_mul, abs_sign, one_mul]
  have q : 0 < srad (P.ship t) := by karith [H.large (P.follow ht)]
  rw [Arch.lat, abs_div, abs_of_pos q, div_le_iff₀ q]
  karith [w, abs_nonneg (srad (P.ship t)-3),
    mul_le_mul_of_nonneg_left (H.large (P.follow ht)) h.sqrt_nonneg]

omit [ArcTheory] [GenericTheory] in
private theorem height_lifts : LiftsOn P.height (card (table c) 1) := by
  have r : LiftsOn (fun t => srad (P.ship t)) (card (table c) 1) := by
    obtain ⟨r, hr⟩ := P.lifts
    exact ⟨fun t => Hall.radius (r t), fun _ ht _ h => Matinee.radius_read (hr ht h)⟩
  unfold height
  simp_rw [H.folds]
  exact (.mul (.const _) ((P.lifts.apply 3).div r
    (fun t ht => ne_of_gt (by karith [H.large (P.follow ht)]))))

private def gain (t : K) :=
  (difZ ((table c).folds i) (P.ship t) ((table c).lineVelAt i ((c.day false).nom x.1) (a.1, t))).1

omit [GenericTheory] in
private theorem ascent (ht : t ∈ card (table c) 1) : HasDifZ P.height t 1 (P.gain t) :=
  ((P.deriv ht).comp (P.follow ht).merid.1).fst

omit [ArcTheory] in
private theorem fast (ht : t ∈ card (table c) 1) (far : 1 ≤ |t|) :
    0.5 ≤ |P.gain t| := by
  have h : |P.gain t + crown * t.sin| ≤ 1e-6 := by
    rw [← sub_neg_eq_add]
    refine (abs_sub_le ..).trans ((add_le_add (splitSpot (P.follow ht).merid.2.2).1
      (show _ ≤ 1e-7 by rw [sub_neg_eq_add]; exact (P.follow ht).needle.y')).trans (by teal H.toFrame))
  have sn : 0.6 ≤ |crown * t.sin| := by
    unfold crown pitch pitchWith
    obtain ⟨l, u⟩ := abs_le.mp (P.clock ht)
    rcases le_abs.mp far with x|x
    · ktrigbox [And.intro x u]
    · ktrigbox [And.intro l (le_neg.mp x)]
  have k := abs_sub (P.gain t + crown * t.sin) (P.gain t)
  rw [add_sub_cancel_left] at k
  karith [sn, k, h]

omit [ArcTheory] in
private theorem far (h : K) (small : h.sqrt ≤ 0.003)
    (ht : t ∈ card (table c) 1) (w : Hot h (P.ship t)) : 1 ≤ |t| := by
  have tall : |P.height t - crown * t.cos| ≤ 2e-7 := (P.follow ht).approx.1
  have short := ((le_abs_self _).trans (P.hot_bound h ht w)).trans small
  by_contra! n
  have : 0.4 ≤ crown * t.cos := by
    unfold crown pitch pitchWith
    ktrigbox [abs_le.mp n.le]
  karith [(abs_le.mp tall).1, short, this]

variable [IntegrationTheory]

/-- Fast passage follows from the hot latitude bound and the mean
value theorem along each branch of the arch. -/
theorem brief (h : K) : Jetty.Brief h P.ship 11 (card (table c) 1) := by
  refine ⟨0, ?_⟩
  intro t ht u hu le side wt wu
  have c₁ := (abs_le.mp (P.clock ht)).1
  have c₂ := (abs_le.mp (P.clock hu)).2
  have pos := K.sqrt_nonneg h.sqrt
  by_cases big : 0.05 ≤ h.sqrt.sqrt
  · karith [c₁, c₂, big]
  push Not at big
  obtain ⟨sm, little⟩ : h.sqrt ≤ 0.003 ∧ h.sqrt ≤ h.sqrt.sqrt := by
    constructor
    · karith [sq_le_sq₀ pos (by karith) |>.mpr big.le, K.sq_sqrt h.sqrt_nonneg]
    · karith [mul_le_mul_of_nonneg_left big.le pos, K.sq_sqrt h.sqrt_nonneg, pos]
  rcases le.eq_or_lt with rfl|lt
  · karith [pos]
  have sub : Icc t u ⊆ card (table c) 1 := Icc_subset_Icc ht.1 hu.2
  obtain ⟨z, hz, e⟩ := mean_valueZ lt (P.height_lifts.mono sub)
    (fun z hz => P.ascent (sub (Ioo_subset_Icc_self hz)))
  have fast := P.fast (sub (Ioo_subset_Icc_self hz)) (by
    rcases side with neg|pos
    · exact (P.far h sm hu wu).trans (abs_le_abs_of_nonpos neg hz.2.le)
    · exact (P.far h sm ht wt).trans (abs_le_abs_of_nonneg pos hz.1.le))
  have m := mul_le_mul_of_nonneg_right fast (sub_nonneg.mpr le)
  have e' := congrArg abs e
  rw [abs_mul, abs_of_pos (sub_pos.mpr lt)] at e'
  have small := (abs_sub (P.height u) (P.height t)).trans
    (add_le_add (P.hot_bound h hu wu) (P.hot_bound h ht wt))
  karith [m, e', small, little, pos]

end Boarding

def upper (c : Coupon) := (table c).dial.1.2 + 1 * (table c).toe

def lower (c : Coupon) := (table c).dial.1.1 - 1 * (table c).toe

namespace Boarding
variable (P : Boarding H i x a)
include P

theorem lower_mem : lower c ∈ card (table c) 1 :=
  left_mem_Icc.mpr (P.time.1.trans P.time.2)

theorem upper_mem : upper c ∈ card (table c) 1 :=
  right_mem_Icc.mpr (P.time.1.trans P.time.2)

theorem wet_lower : Splash c (P.ship (lower c)) :=
  let m := H.meets (P.follow P.lower_mem)
  ⟨m.wet (.inl (by simp [lower])), m.level⟩

theorem wet_upper : Splash c (P.ship (upper c)) :=
  let m := H.meets (P.follow P.upper_mem)
  ⟨m.wet (.inr (by simp [upper])), m.level⟩

theorem cruise [ArcTheory] [GenericTheory] [IntegrationTheory] (h : K) :
    Jetty.Cruise h P.ship (lower c) (upper c) :=
  ⟨P.lifts, 11, by karith,
    by karith [(abs_le.mp (P.clock P.lower_mem)).1, (abs_le.mp (P.clock P.upper_mem)).2],
    fun _ ht _ hu => P.lip ht hu, P.brief _⟩

end Boarding

/-! ### The visa crossing test

Follow an earlier slot forward. From a suitably exposed start it
retains `Lead`, sufficient to ensure the good sign at any crossing
with a later slot. Our slots use identical apron and value scores.
-/

variable [PiecerAll] [Fit]

/-- First-day value. -/
abbrev grade (c : Coupon) (i : Beam) := value c (token i) false false

namespace Exhibit
variable (H)
include H

theorem charge (h : 0 ≤ grade c i x) : 50 * fee c false ≤ stamp c i false x := by
  simpa only [add_zero] using (H.le_value (by karith) (by karith)).mp h

theorem embark (dry : ¬ Splash c x.2)
    (h : 0 ≤ grade c i x) : ∃ a, Boarding H i x a :=
  H.board dry ((mul_pos (by karith) (H.price _).1).le.trans (H.charge h))

theorem thin (h : grade c i x ≤ 2) : stamp c i false x ≤ 2 * margin (table c) :=
  ((H.value_le (by karith) (by karith)).mp h).trans (by teal H.toFrame [H.price false])

theorem grade_lt (h : grade c i x ∈ Icc (0:K) 2) {y : Pin}
    (lt : stamp c i false x < stamp c i false y) : grade c i x < grade c i y := by
  obtain ⟨lo, hi⟩ : -70 < grade c i x ∧ grade c i x < 30 :=
    ⟨lt_of_lt_of_le (by karith) h.1, lt_of_le_of_lt h.2 (by karith)⟩
  exact lt_of_not_ge fun le =>
    lt.not_ge (((H.value_le lo.le hi).mp le).trans ((H.le_value lo hi.le).mp le_rfl))

end Exhibit

namespace Boarding
variable (P : Boarding H i x a)
include P

theorem grade_eq {t} (ht : t ∈ card (table c) 1) :
    grade c i (x.1, P.ship t) = grade c i x := by
  rw [grade, H.value_eq, H.value_eq, P.pay_eq ht]

theorem edge (h : grade c i x ≤ 2) : Edge H.toFrame i ((c.day false).nom x.1) x.2 a :=
  ⟨P.toPose, H.card_board P.time, (abs_of_nonneg P.paid).trans_le (H.thin h)⟩

private theorem prior [GenericTheory] (h : grade c i x ≤ 2)
    (clear : ∀ k : Beam, k.num < i.num → grade c k x ≤ 2) : Lead (table c) i a :=
  (P.edge h).lead P.time fun e =>
    H.thin (clear ⟨.a, i.south⟩ (by rcases i with ⟨_, _ | _⟩ <;> cases e <;> decide))

theorem inclines [GenericTheory] [ArcTheory] {j : Beam} (order : i.num < j.num)
    (h : grade c i x ∈ Icc (0:K) 2)
    (clear : ∀ k : Beam, k.num < i.num → grade c k x ≤ 2)
    {live : K → Prop} (dry : ∀ t, live t → ¬ Splash c (P.ship t)) :
    Jetty.Inclines live (fun t => grade c j (x.1, P.ship t)) (grade c i x) a.2 (upper c) := by
  intro t ht lv eq u hu ne
  beta_reduce at eq ⊢
  rw [uIcc_of_le (show _ ≤ upper c from P.time.2)] at ht
  rw [uIcc_of_le ht.2] at hu
  have time : t ∈ card (table c) 1 := ⟨P.time.1.trans ht.1, ht.2⟩
  have L : Lead (table c) i (a.1, t) := fun e =>
    ⟨(P.prior h.2 clear e).1, (P.prior h.2 clear e).2.trans ht.1⟩
  have s : grade c j (x.1, P.ship t) ∈ Icc (0:K) 2 := eq.symm ▸ h
  obtain ⟨_, Q⟩ := H.embark (dry t lv) s.1
  have E := (P.along time).edge ((P.grade_eq time).trans_le h.2)
  have N := Q.edge s.2
  have k := earlier order (E.compare Q.toPose).1
  have test := E.course (show Sense i t 1 from
    ⟨by rw [abs_one]; exact ⟨by karith, by karith⟩,
      fun _ => zero_lt_one,
      fun hr => False.elim (by karith [hr, (E.knot N k L).past])⟩)
  rw [one_smul] at test
  have pos := lt_of_lt_of_le (a := 0) (by teal H.toFrame) (N.inward_from_earlier E k L test)
  obtain ⟨v, hv, rise⟩ := Jetty.rises_right ((P.deriv time).comp
    (H.hol_dust j false (x.1, P.ship t))) pos (lt_of_le_of_ne hu.1 ne.symm)
  exact ⟨v, hv, eq.symm.trans_lt (H.grade_lt s rise)⟩

end Boarding

/-! ### Gate cover and visa criterion -/

def slotFor (p : Year.Color × Bool) : Beam := ⟨copy p.1, p.2⟩

omit [Zoom] in
theorem index {n : ℕ} (h : n ∈ (Piecer.piece .arc).slots) : ∃ i : Beam, i.num = n :=
  ⟨beam n, num_beam (Fit.slots ▸ h)⟩

omit [Zoom] in
theorem uses {p} :
    Jetty.uses .arc i.num p ↔ Jetty.adm .arc p ∧ slotFor p = i := by
  rw [Jetty.uses, Fit.slot]
  exact and_congr_right (fun _ =>
    (show Function.Injective Beam.num from Function.LeftInverse.injective beam_num).eq_iff)

/-- Gate marker in spacetime. -/
def beacon (c : Coupon) (p : Year.Color × Bool) (x : Pin) :=
  (table c).post (slotFor p) (c.y.nom x.1)
    (Green.recipe.gate (table c) (shade p.1)) x.2

theorem Boarding.beacon_eq (P : Boarding H i x a) {p} (h : Jetty.uses .arc i.num p) :
    beacon c p x = Green.recipe.gate (table c) (shade p.1) (a.1 2) := by
  rw [beacon, (uses.mp h).2]
  exact P.post _

theorem Boarding.cover (P : Boarding H i x a)
    (bands : Green.Bands H.dw (Green.recipe.gate (table c))) :
    ∃ p, Jetty.uses .arc i.num p ∧ 1 ≤ beacon c p x := by
  obtain ⟨s, e⟩ := bands.cover (a.1 2)
  have h : Jetty.uses .arc i.num (color i.copy s, i.south) := by
    rw [uses, Jetty.adm, Fit.colors]
    exact ⟨color_mem .., congrArg (fun j => Beam.mk j i.south) (copy_color ..)⟩
  refine ⟨_, h, ?_⟩
  rw [P.beacon_eq h, shade_color, e]

theorem apron (b : Brochure) (v : K) (n : ℕ) :
    ((Piecer.piece .arc).sleeveK b.print (b.ledger v) n).apron =
    ((Piecer.piece .arc).sleeveK b.print (b.ledger v) n).val false := by
  rw [Fit.eq]
  rfl

/-- Disc stability for the gate or grade markers. -/
def Stable (b : Brochure) :=
  Jetty.Durable (fun x y => ∃ t, shiftT t x.2 = y.2 ∧ Wallet.Tick b x.1 y.1 t)
    (b.slip.x * ADS.c 100)

variable [GenericTheory] [ArcTheory] [IntegrationTheory]
variable (H)
include H

/-- It suffices that the marker values are stable, toe points can
be salvaged and the pen apertures cover at the stated depth. -/
theorem Exhibit.pass [Loom]
    (bands : Green.Bands H.dw (Green.recipe.gate (table c)))
    (grades : ∀ i, Stable c.y (grade c i))
    (gates : ∀ p, Stable c.y (beacon c p))
    (wet : ∀ v {x}, Splash c x →
      Gulf.Salvage c.y ((Role.arc.rank.val : ℤ) - 1) 10 v x)
    (span : ∀ p (x : Pin), Jetty.adm .arc p → ¬Splash c x.2 →
      let depth := stamp c (slotFor p) false
      50 * fee c false ≤ depth x → 0 < beacon c p x →
      Jetty.Span (Jetty.pen c.y .arc p x.1) {y | depth (x.1, y) = depth x} x.2) :
    Jetty.pass c.y .arc := by
  simp only [Jetty.pass, apron]
  refine ⟨?_, beacon c, fun p _ => gates p, ?_⟩
  · intro n hn
    obtain ⟨i, rfl⟩ := index hn
    exact grades i
  intro v
  constructor
  · exact fun h _ _ => ⟨_, h, min_le_right ..⟩
  · intro n x hn live h
    obtain ⟨i, rfl⟩ := index hn
    change 0 ≤ grade c i (v, x) at h
    obtain ⟨_, P⟩ := H.embark (x := (v, x)) (mt (wet v) live) h
    exact P.cover bands
  · intro n x p hn owner live h on
    obtain ⟨i, rfl⟩ := index hn
    obtain ⟨adm, rfl⟩ := uses.mp owner
    change 0 ≤ grade c (slotFor p) (v, x) at h
    obtain ⟨b, pos, shine, canvas, further⟩ :=
      span p (v, x) adm (mt (wet v) live) (H.charge h) on
    refine ⟨b, pos, shine, canvas, fun t showCanvas _ => (min_le_right ..).trans_eq ?_⟩
    change grade c (slotFor p) (v, x) = grade c (slotFor p) (v, _)
    rw [grade, H.value_eq, H.value_eq]
    exact congrArg _ (further t showCanvas).symm
  · intro n x hn live h
    obtain ⟨i, rfl⟩ := index hn
    change 0 ≤ grade c i (v, x) at h
    obtain ⟨_, P⟩ := H.embark (x := (v, x)) (mt (wet v) live) h
    refine ⟨_, _, _, _, P.time, P.embark, P.cruise _, wet v P.wet_lower, wet v P.wet_upper, ?_, ?_⟩
    · intro t ht _
      refine ⟨(min_le_right ..).trans_eq (P.grade_eq ht).symm,
        fun p hp _ => (min_le_right ..).trans_eq ?_⟩
      exact (P.beacon_eq hp).trans ((P.along ht).beacon_eq hp).symm
    · intro weak clear m hm order _
      obtain ⟨j, rfl⟩ := index hm
      exact .inr (P.inclines order ⟨h, weak⟩
        (fun k => clear k.num (token_valid k)) (fun _ => mt (wet v)))

/-! ### Routing to waste -/

namespace Exhibit
variable {v A δ : K} {z : K4}

omit [PiecerAll] [Fit] in
/-- Follow a cruise through the zone to a toe, which is already in
the cap layer. -/
theorem route {course : Jetty.Course}
    (wet : ∀ {x}, Splash c x → x ∈ course.reach 3)
    (paid : 0 ≤ stamp c i false (v, z))
    (zone : ∀ x, stamp c i false (v, x) = stamp c i false (v, z) →
      x ∈ course.zone Role.arc.rank) :
    z ∈ course.reach Role.arc.rank := by
  have before {x} (w : Splash c x) : x ∈ course.before Role.arc.rank :=
    .inr ⟨3, by decide, wet w⟩
  by_cases w : Splash c z
  · exact course.promote (before w)
  obtain ⟨_, P⟩ := H.board (x := (v, z)) w paid
  exact course.via (.inr ⟨_, _, _, _, _, P.cruise _, P.time, P.upper_mem, P.embark, before P.wet_upper,
    fun _ ht => .inl (zone _ (P.pay_eq (uIcc_subset_Icc P.time P.upper_mem ht)))⟩)

open Jetty (returnCourse probe)
variable [Grain] [Peaks] [Iron] [Scheme]
  (lo : A ∈ Icc (10:K) 12.5)
  (small : δ ∈ Ioc 0 ((table c).d ^ s 700))
  (wet : ∀ {x}, Splash c x → x ∈ (returnCourse c v A δ).reach 3)

include lo small wet

theorem renewal (paid : δ ≤ stamp c i false (v, z) - (50+A) * fee c false) :
    z ∈ (returnCourse c v A δ).reach Role.arc.rank := by
  have p := sub_nonneg.mp (small.1.le.trans paid)
  apply H.route wet ((mul_nonneg (by karith [lo.1]) (H.price false).1.le).trans p)
  intro x eq
  refine ⟨_, token_valid i, rfl,
    (H.le_value (by karith [lo.1]) (by karith [lo.2])).mpr (p.trans_eq eq.symm), ?_⟩
  intro y _
  rw [reply_eq]
  change δ ≤ stamp c i false (v, x) - _
  rw [eq]
  exact paid

theorem renewal_of_solid (h : margin (table c) ≤ stamp c i false (v, z)) :
    z ∈ (returnCourse c v A δ).reach Role.arc.rank :=
  H.renewal lo small wet (i := i) <| le_sub_iff_add_le.mpr <|
    le_trans (by teal H.toFrame [lo, small, H.price false]) h

theorem colony : Jetty.Colony c v A δ .arc where
  landed role valid _ _ solid :=
    let ⟨_, eq⟩ := token_of role valid
    H.renewal_of_solid lo small wet (solid_iff.mp (eq ▸ solid))
  coated role coat paid := by
    obtain ⟨_, rfl⟩ := token_of role coat.2.1.valid
    rw [reply_eq] at paid
    exact H.renewal lo small wet paid
  radial e := by cases e

end Exhibit

end Orbit

/-!
## Using a venue

The arch score uses the recess width `deep` as its step size. We
check the resulting scaling and stability properties: shrinkage
and small drift through a year change; blur resistance of the score,
of the gate mark in spacetime, and of solid cover (latter at somewhat
different prices).

With these checks we can produce the `Exhibit` given geometric
services for the stagebills in a valid ensemble (and `Backdrop`
once we have the rim layer around). Thus we can apply all the
coupon results, and we do the final verifications with actual
pens, including matching (silver). Also applies to single
stagebills, by duplication.
-/

section Bill
open D.Geo (AtLeast)

section
variable [Request] [Design] [Forecast] [Block] [Zoom]

omit [Request] [Design] [Forecast] [Block] in
theorem atLeast {x y : K} {a : ℝ} (h : High 0 (x-y)) (hx : AtLeast x a) :
    AtLeast y a := by
  apply hx.trans
  intro r hr
  rw [abs_one, mul_one]
  suffices x-y ≤ K.real r by karith [this]
  have p : 0 < K.real r := map_zero K.real ▸ K.real_strictMono hr
  exact (le_abs_self _).trans ((h.abs_lt (ExactPrice.real hr.ne').low).le.trans_eq (abs_of_pos p))

namespace Till

/-- Price of the step size. -/
def rate (c : Coupon) (d : Bool) : ℝ := (c.day d).slip.fee.deep

/-- Price of blurring. -/
def fare (c : Coupon) : ℝ := (c.day false).slip.x * ADS.c 100

end Till
end

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

/-- Work in an ensemble and hired venue. -/
structure Till (m : Ensemble) (C : Ceiling) : Prop where
  venue : Venue (province m.coupon) C
  ok : m.OK (province m.coupon)

namespace Till
open scoped Fly.Chill

variable {p : Province} {m : Ensemble} {C : Ceiling}

omit [Rider] [PiecerAll] in
theorem recover (h : m.OK p) : province m.coupon = p := by
  change (⟨(shadowCard m.y.b.print).venue, m.y.b.hall⟩ : Province) = p
  rw [h.y.card, h.y.hall]

theorem of (h : m.OK p) (v : Venue p C) : Till m C :=
  ⟨(recover h).symm ▸ v, (recover h).symm ▸ h⟩

theorem hire [House] (hp : p.OK) (h : m.OK p) : ∃ C, Till m C :=
  let ⟨_, v⟩ := House.hire hp; ⟨_, of h v⟩

/-- Day of an ensemble in the coupon convention. -/
def bill (m : Ensemble) (d : Bool) : Stagebill :=
  ⟨(m.day d).i, m.coupon.day d, (m.day d).w⟩

omit [Rider] [PiecerAll] in
theorem bill_ok (h : m.OK p) (d : Bool) : (bill m d).OK p := by
  cases d
  · exact h.y
  · exact h.z

variable (T : Till m C)
include T

theorem service (d) : Service (province m.coupon) C (bill m d) :=
  T.venue.serve (bill_ok T.ok d)

theorem guest (d) {a : Take} (r : a.role = .arc) (b : a.b = m.coupon.day d) :
    Guest (province m.coupon) C a (Arch.rate a) :=
  T.venue.guest (bill_ok T.ok d) r b

theorem theatre : Theatre (province m.coupon) C :=
  (T.service false).toTheatre

theorem hall (d) : (m.coupon.day d).hall = m.coupon.y.hall :=
  (T.service d).event.hall

theorem solo (h : m.coupon.pair = false) : m.coupon.day true = m.coupon.day false :=
  congrArg Stagebill.b (T.ok.solo (by change m.pair = false at h; simp [h])).symm

theorem bands : Green.Bands Calendar.dw (Green.recipe.gate (table m.coupon)) :=
  T.theatre.assured.bands

theorem limit (d) : (bill m d).w ≤ (m.coupon.day d).slip.x * ADS.c 95 :=
  (T.service d).event.width

theorem booth (i d) : (table m.coupon).Booth i (m.coupon.day d).nom Calendar.dw (bill m d).w :=
  (T.service d).booth i

theorem season (d v) : (table m.coupon).Season C.C C.E ((m.coupon.day d).nom v) :=
  (T.service d).season v

theorem hol_nom (d v x) : HolAt ((m.coupon.day d).nom v) x := by
  obtain ⟨_, h⟩ := (T.season d v).width
  exact (h.hol x).at_disc mem_disc_self

def frame [GenericTheory] [ArcTheory] [AxK.Theory] : Frame (table m.coupon) where
  dw := Calendar.dw
  C := C.C
  E := C.E
  strung := T.theatre.strung
  usable := T.theatre.usable
  tickets := T.theatre.tickets
  fold_bound i _ h := difZ_folds_bound (province m.coupon) i h

/-! ## Accounting -/

theorem slot (j) : Calendar.Stamp (Calendar.dw * s j) ((table m.coupon).d ^ s j) :=
  (Calendar.Tag.of_exact T.theatre.strung.exact_d T.theatre.strung.d_pos).pow _

theorem beacon_width (p) :
    UniformZ (Forge.boothCost Calendar.dw (bill m false).w) (beacon m.coupon p) :=
  (T.booth _ false).post (T.bands.range _) (T.bands.uniform _)

theorem beacon_price (p x) : Price 0 (beacon m.coupon p x) := by
  unfold beacon Forge.post
  split
  · unfold Forge.postAt
    exact Price.one.of_le
      (mul_nonneg (K.smoothTransition.nonneg _) (T.bands.range ..).1)
      ((mul_le_of_le_one_left (T.bands.range ..).1 (K.smoothTransition.le_one _)).trans (T.bands.range ..).2)
  · exact .zero

variable [Cash]

theorem capital (d) : Capital (m.coupon.day d).slip :=
  (Cash.audit T.venue.ok (bill_ok T.ok d)).capital

theorem move : m.coupon.pair → Move (m.coupon.day false) (m.coupon.day true) :=
  Cash.move T.venue.ok T.ok

theorem step (d) : Calendar.Stamp (rate m.coupon d) (fee m.coupon d) :=
  (T.capital d).tailored.stamps.deep

theorem bound (d) : Calendar.dw * s 639 < rate m.coupon d :=
  (T.capital d).patterns.deep_lb

theorem rate_mono (p : m.coupon.pair) : rate m.coupon false < rate m.coupon true :=
  (Calendar.margin_mul (T.capital false).tailored.deep_pos).trans (T.move p).interlace.deep

theorem shrink (p : m.coupon.pair) : High 0 (fee m.coupon true / fee m.coupon false) :=
  ((T.step true).div (T.step false)).price.high (sub_pos.mpr (T.rate_mono p))

/-- The step size costs little compared with the first-year rate
`x`, even on the second day. -/
theorem cheap (d) : rate m.coupon d < (m.coupon.day false).slip.x := by
  have h := (T.capital d).tailored
  have old := (Calendar.margin_mul h.deep_pos).trans h.deep_finer
  have e := old.trans ((Calendar.margin_mul h.finer_pos).trans h.finer_old)
  refine e.trans_le ?_
  have f := (T.capital false).tailored
  have one := ((Calendar.margin_mul f.old_pos).trans f.old_mul).le
  cases d
  · exact one
  · cases p : m.coupon.pair
    · rwa [T.solo p]
    · exact (T.move p).interlace.old.le

theorem save (d) : rate m.coupon d + Calendar.dw * s 623 < fare m.coupon := by
  unfold fare
  refine lt_of_lt_of_le (add_lt_add_of_lt_of_le (T.cheap d) le_rfl) ?_
  price [(T.bound d).trans (T.cheap d), Calendar.dw_nonneg]

/-- A difference paid for, tested in step units. -/
theorem budget (d) {x y} (h : Price (fare m.coupon) y)
    (b : |x| ≤ y / (table m.coupon).d ^ s 623) :
    High 0 (x / fee m.coupon d) := by
  have e : Price (fare m.coupon - Calendar.dw * s 623) x :=
    (h.div (T.slot 623).low).of_abs_le (b.trans (le_abs_self _))
  exact (e.div (T.step d).low).high (sub_pos.mpr (lt_sub_iff_add_lt.mpr (T.save d)))

theorem booths : Forge.boothCost Calendar.dw (bill m false).w ≤ fare m.coupon := by
  unfold fare Forge.boothCost Forge.fee
  price [T.cheap false, T.bound false, Calendar.dw_nonneg, T.limit false]

theorem fare_move : fare m.coupon < moveFee (m.coupon.day false).slip := by
  unfold fare moveFee
  price [T.cheap false, T.bound false, Calendar.dw_nonneg]

theorem safe_price :
    Calendar.dw * s 650 < (m.coupon.day false).slip.x / (m.coupon.day false).slip.page.v 244.25 := by
  have b := (T.capital false).patterns.x_base
  eprice [b, Calendar.dw_nonneg]

/-! ### Year change -/

variable [GenericTheory] [ArcTheory]

theorem jump (p : m.coupon.pair) (v) :
    Forge.jump ((m.coupon.day false).nom v) ((m.coupon.day true).nom v) (mon (fare m.coupon)) := by
  intro x j hj a ha
  have hjet : Price (moveFee (m.coupon.day false).slip)
      (iterZ j ((m.coupon.day false).nom v - (m.coupon.day true).nom v) x a) := by
    have cases : j = 0 ∨ j = 1 := by omega
    rcases cases with rfl|rfl
    · rw [iterZ_zero]
      exact (T.move p).price v x
    · have pa : Price 0 a :=
        Cart.price_size.mp (Price.one.of_le (Cart.size_nonneg _) ha)
      simp only [iterZ_succ 0, iterZ_zero]
      have e := (T.hol_nom false v x).difZ_sub (T.hol_nom true v x) (a 0)
      exact e.symm ▸ (T.move p).dif v x _ (pa.apply 0)
  have l := ((Cart.price_size.mpr hjet).high T.fare_move).abs_lt
    (Calendar.Tag.mon _).low
  exact ((le_abs_self _).trans l.le).trans_eq (abs_of_pos (mon_pos _))

theorem drift (i x) :
    High 0 ((stamp m.coupon i true x - stamp m.coupon i false x) / fee m.coupon false) := by
  cases p : m.coupon.pair
  · unfold stamp
    rw [T.solo p, sub_self, zero_div]
    exact .zero
  · apply T.budget false (Price.mon _)
    rw [abs_sub_comm]
    exact (T.theatre.tickets.shift (T.season ..) (T.season ..)).dust (T.jump p _) _

variable [AxK.Theory]

def exhibit : Exhibit m.coupon where
  toFrame := T.frame
  card d := (T.service d).event.card
  cycle d := (T.service d).cycle
  meets P := T.theatre.meets P.season P.reads
  place P := T.theatre.place P.season P.reads
  folds := folds_eq (province m.coupon)
  stamp_lifts i d := (T.booth i d).dust.lifts
  stamp_hol i d x := ((T.booth i d).dust.hol x).at_disc mem_disc_self
  price d := ⟨(T.step d).pos, ((T.step d).lt (T.slot _) (T.bound d)).le⟩
  solo := T.solo
  shrink := T.shrink
  drift := T.drift

/-! ### Blur resistance -/

theorem blur [Fit] (i d w) {x y : Pin} (b : y ∈ disc (fare m.coupon) x) {a} :
    AtLeast (value m.coupon (token i) d w x) a → AtLeast (value m.coupon (token i) d w y) a := by
  rw [T.exhibit.value_eq, T.exhibit.value_eq]
  exact atLeast (score_high (T.step d).pos (T.budget d (Cart.price_size.mpr (mem_disc.mp b).sub_symm.price)
    ((T.booth i d).lip x y)))

omit [GenericTheory] [ArcTheory] [Cash] in
theorem tick {x y : Pin} {t} (h : shiftT t x.2 = y.2) (k : Wallet.Tick m.coupon.y x.1 y.1 t)
    (i) :
    Playback.Replay (table m.coupon) i i (m.coupon.y.nom x.1) (m.coupon.y.nom y.1) x.2 y.2 := by
  rw [← h]
  exact (T.service false).tick k.nom i _

omit [GenericTheory] in
theorem gates (p) : Stable m.coupon.y (beacon m.coupon p) where
  lifts := (T.beacon_width p).lifts
  fixed := by rintro _ _ ⟨_, h, k⟩; exact (T.tick h k _).post _
  stable {_ x y} _ b :=
    atLeast (mem_disc.mp (((T.beacon_width p).hol x).mapsTo_disc
      (fun _ _ => T.beacon_price ..) ((mem_disc.mp b).mono T.booths))).sub_symm

theorem grades [Fit] (i) : Stable m.coupon.y (grade m.coupon i) where
  lifts := T.exhibit.value_lifts ..
  fixed := by
    rintro _ _ ⟨_, h, k⟩
    rw [grade, T.exhibit.value_eq, T.exhibit.value_eq]
    exact congrArg _ (T.tick h k i).dust
  stable _ b := T.blur _ _ _ b

/-! ### Safe zone -/

theorem safe [Fit] (i) (v) {x}
    (paid : margin (table m.coupon) ≤ stamp m.coupon i false (v, x)) :
    ∀ y ∈ disc (m.coupon.y.slip.x / m.coupon.y.slip.page.v 244.25) x,
      19 ≤ value m.coupon (token i) false false (v, y) := by
  intro y b
  let H := T.exhibit
  apply (H.le_value (by karith) (by karith)).mpr
  have n := ((Cart.high_size.mpr (mem_disc.mp b)).mono T.safe_price.le).abs_lt (T.slot 650).low
  rw [abs_of_pos (T.slot 650).pos] at n
  have e := H.near_stamp i false false (x := (v, y)) (y := (v, x)) ((le_abs_self _).trans n.le)
  teal T.frame [e, paid, H.price false]

variable [Forecast.Ready]

omit [Cash] [GenericTheory] [ArcTheory] [AxK.Theory] in
theorem tiny (d) :
    (m.coupon.day d).slip.dial.a ≤ (table m.coupon).d ^ s 611 ∧
    (m.coupon.day d).slip.dial.Hdiam ≤ (table m.coupon).d ^ s 611 := by
  have h : Fly.Chill (m.coupon.day d).hall.d (Fly.Chill.flakes (m.coupon.day d).slip.dial) :=
    Fly.Chill.event T.venue.ok (T.service d).event
  rw [T.hall] at h
  change Fly.Chill (table m.coupon).d _ at h
  chill h []

variable [Fit]

section
variable [Iron] [Scheme]

theorem dock (d i) : Gulf.Dock m.coupon d (token i) where
  blur _ b _ _ _ := T.blur i d false b
  layout := by
    intro x l _ _
    let H := T.exhibit
    obtain ⟨_, P⟩ := H.read_value (l.symm.imp_left (le_trans (by karith)))
    have lv := H.level P
    constructor
    · rw [T.hall]
      teal T.frame [lv, T.tiny d]
    · rw [T.hall]
      exact H.floor P
    · intro _
      rw [T.hall]
      teal T.frame [lv, T.tiny d]
    · intro h
      exact False.elim ((by decide : (5:ℤ) ≠ 3) h)
    · intro _
      rw [Gulf.collar, T.hall]
      change 4 * (table m.coupon).d ^ s 630 ≤ _
      exact le_trans (by teal T.frame) lv

end

/-! ## Applying the tests at valid coupons -/

def single (m : Ensemble) (d : Bool) (color : Year.Color) (crop : Crop) : Take :=
  ⟨.arc, color, crop, false, m.coupon.day d⟩

omit [Forecast.Ready] in
theorem span (p : Year.Color × Bool) (x : Pin) (dry : ¬ Splash m.coupon x.2) :
    let depth := stamp m.coupon (slotFor p) false
    50 * fee m.coupon false ≤ depth x →
    0 < beacon m.coupon p x →
    Jetty.Span (Jetty.pen m.coupon.y .arc p x.1) {y | depth (x.1, y) = depth x} x.2 := by
  dsimp only
  intro paid on
  let H := T.exhibit
  obtain ⟨_, P⟩ := H.read_stamp (le_trans (by teal T.frame [H.price false]) paid)
  have d : ¬ Rim.Wet m.coupon.y.hall x.2 := fun w => dry ⟨w, H.level P⟩
  let a := single m false p.1 .full
  have g := T.guest false (a := a) rfl rfl
  obtain ⟨b, sh, canvas, pos⟩ := g.cover (v := x.1) (e := p.2) d paid on
  refine ⟨b, pos, (le_trans (by karith) sh.ge), (le_trans (by karith) canvas.ge), ?_⟩
  intro s hs
  let f := a.half p.2 x.1
  have read {b} (h : 0 < f.canvas b) :
      stamp m.coupon (slotFor p) false (x.1, f.win.pos b) =
      (table m.coupon).border (slotFor p) (b.1 2) :=
    g.dust (g.visible_canvas h)
  have e := read (canvas.symm ▸ zero_lt_one)
  rw [pos] at e
  exact (read (lt_of_lt_of_le (by karith) hs)).trans e.symm

variable [Grain] [Peaks]

theorem jewel (i : Beam) (v) (x) (paid : margin (table m.coupon) ≤ stamp m.coupon i false (v, x)) :
    Jetty.jewelZone m.coupon v (token i) x := by
  let H := T.exhibit
  obtain ⟨_, P⟩ := H.read_stamp (le_trans (by teal T.frame) paid)
  refine ⟨le_trans ?_ (H.level P), ?_, ?_, T.safe i v paid⟩
  · change 0.45 * (m.coupon.day false).slip.dial.Hdiam ≤ _
    teal T.frame [T.tiny false]
  · apply le_of_sq_le_sq _ (cylrad_nonneg _)
    rw [eq_sub_of_add_eq (srad_sq' x).symm]
    teal T.frame [grain, P.radius, (show |x 3| ≤ 2.996 from H.axial_bound P)]
  · change _ ≤ _ - (table m.coupon).d ^ s 260
    teal T.frame [H.R_band P, peakK_bound (sdir x 2)]

variable [Iron] [Scheme]

/-- The front strip reaches waste for both dawn and renewal. -/
theorem seam [IntegrationTheory] (flow : Rim.Flows m.coupon) {x}
    (f : Bridge.Bay.Front m.coupon.y x)
    (close : Bridge.Bay.gap m.coupon.y x ≤ 1e4 * Bridge.stripe m.coupon.y.hall) :
    Bridge.Bay.Seam m.coupon x := by
  let H := T.exhibit
  let i := marker (Bridge.Bay.south x)
  have paid (v) := H.anchor f close (i := i) rfl false v
  constructor
  · intro age dawn v
    apply H.route (fun w => flow.dawn age dawn v w.1) (H.margin_pos.le.trans (paid v))
    exact fun _ same => ⟨_, token_valid i, rfl, T.jewel _ _ _ ((paid v).trans_eq same.symm)⟩
  · intro v A δ lo small
    exact H.renewal_of_solid lo small (fun w => flow.renewal v A δ lo small w.1) (paid v)

/-! ### Snagging a taper in the cap layer -/

omit [Forecast.Ready] [Cash] [GenericTheory] [ArcTheory] [AxK.Theory]
  [Grain] [Peaks] [Iron] [Scheme] in
theorem snag {d color crop e v b} :
    let f := (single m d color crop).half e v
    0 < f.light b → 0 < f.shine b.1 → f.canvas b ≤ 0.94 →
      Splash m.coupon (f.win.pos b) := by
  dsimp only
  intro l s h
  have g := T.guest d (a := single m d color crop) rfl rfl
  have hb := g.visible_light l
  exact ⟨g.snag hb s (by karith [h]), (g.meetsAt hb).level⟩

omit [Forecast.Ready] [Cash] [GenericTheory] [ArcTheory] [AxK.Theory] [Scheme] in
theorem sparks (flow : Rim.Flows m.coupon) (age : m.coupon.y.slip.age = 0)
    (dawn : m.coupon.dw = 1) (v) : Jetty.Sparks m.coupon v .arc where
  taper p _ _ := by
    dsimp only
    intro l s _ h
    exact .inr ⟨3, by decide, flow.dawn age dawn v (T.snag
      (d := false) (color := p.1) (crop := .full) (e := p.2) (v := v) l s h).1⟩
  exit e := by cases e

variable [Rim.Ripple]

def backdrop : Backdrop m.coupon where
  toExhibit := T.exhibit
  spray := Rim.Ripple.spray T.venue.ok T.ok
  diam d := by teal T.frame [T.tiny d]

/-- Walks and lights of actual pens. -/
theorem hops : Hops m.coupon .arc := by
  intro color _ d v crop e
  let a := single m d color crop
  let i := beamOf a e
  rw [show Zinc.token .arc color e = token i by rw [Zinc.token, Fit.slot]; rfl]
  let f := a.half e v
  have g := T.guest d (a := a) rfl rfl
  change Hop _ _ _ _ f
  constructor
  · exact token_valid i
  · intro b h
    have hb : f.Visible b := h.elim g.visible_light Or.symm
    exact flag_iff.mpr ((g.border hb).trans_eq (g.dust hb).symm)
  · intro l s t ls lt side
    have hs := g.visible_light ls
    apply T.exhibit.march
      (Icc_subset_Icc le_rfl (by karith) (g.pace (l 2))) _
      (g.border hs) (g.time hs) (g.time (g.visible_light lt))
    · intro r h
      exact (g.further hs h).1.2.symm
    · have sw := g.switch e v (l, s)
      rcases side with ⟨st, x⟩|⟨ts, x⟩
      · rw [ite_eq_left st]; exact sw.1 (.inl x)
      · rw [ite_eq_right ts.not_gt]; exact sw.2 (.inl x)
  · intro b lb sh _ cv _ w
    obtain ⟨Y, h, valid, buried, -⟩ := T.backdrop.bury false
      (x := (v, f.win.pos b)) (T.snag lb sh cv)
    exact ⟨Y, valid, by unfold Zinc.Token.rank; rw [h]; exact (by decide : (3:ℤ) < 5), buried w⟩

variable [Loom] [Bank]

omit [Fit] [Scheme] in
theorem salvage (v) {x} (w : Splash m.coupon x) :
    Gulf.Salvage m.coupon.y 4 10 v x := by
  refine .inl (AtLeast.of_le ?_)
  rw [map_ofNat]
  exact le_trans (by karith) ((T.backdrop.wet_cost
    (by decide : (3:ℤ) ≤ 4) false false (x := (v, x)) w).trans_eq
      ((Bank.gold T.venue.ok T.ok).through _ _ _).symm)

theorem unloads [IntegrationTheory] (flow : Rim.Flows m.coupon) :
    Jetty.Unloads m.coupon .arc :=
  ⟨T.exhibit.pass T.bands T.grades T.gates T.salvage (fun p x _ => T.span p x),
    fun _ => ⟨
      fun v A δ ha hd => T.exhibit.colony ha hd (fun w => flow.renewal v A δ ha hd w.1),
      T.sparks flow⟩⟩

/-! ### Silver: local recovery through mask -/

open Wallet (mask Silvering)

variable {v : K} {P : Panel} {l : ℝ}

omit [Bank] [Rim.Ripple] [Forecast.Ready] in
/-- Use walks to see the zone back to the hinge. Thus metric
agreement on the zone will supply the needed tip match. -/
theorem mask_back (glaze : Glaze m.coupon v P l)
    (d : Bool) {a : Take} (r : a.role = .arc) (eq : a.b = m.coupon.day d)
    {e b} (showing : (a.half e v).Shows b)
    (inside : (a.half e v).win.pos b ∈ mask m.coupon.y v P l)
    {s} (hs : s ∈ uIcc 0 b.2) :
    (a.half e v).guide.Z (b.1, s) ∈ mask m.coupon.y v P l := by
  let j := beamOf a e
  let L := atLine (province m.coupon) a
  have g := T.guest d r eq
  have hb := g.visible_shows showing
  rw [(g.glimpse hb).pos s (g.duration hb hs) |>.2, eq]
  have read : T.exhibit.Read j d (v, (a.half e v).win.pos b) (L b) := by
    refine ⟨T.exhibit.season .., ?_⟩
    dsimp only
    rw [← eq]
    exact g.reads hb
  apply T.exhibit.retrieve glaze read (g.board hb) inside
  · have h := g.border hb
    rw [eq] at h
    exact le_trans (show 30 * fee m.coupon d ≤ 43 * fee m.coupon d by karith [(T.step d).pos]) h
  · change (L (b.1, s)).2 ∈ _
    rw [show j.copy.hinge = (L (b.1, 0)).2 by simp [L, j, atLine, beamOf, Green.Paint.align]]
    exact (g.mono b.1).monotone.mapsTo_uIcc hs

variable [Facia] [Lock]

theorem silver {n : Ensemble} (ok : n.OK (province m.coupon)) {w}
    (swap : Silvering m.coupon n.coupon v w P l) :
    Test m.coupon n.coupon v w P l .arc := by
  have glaze := (Bank.gold T.venue.ok T.ok).silverGlaze
    (Lock.frame T.venue.ok T.ok.y) swap
  constructor
  · intro _ x _ r valid hx hi
    obtain ⟨i, rfl⟩ := token_of r valid
    have s := T.venue.serve (bill_ok ok true)
    rw [T.backdrop.silver (x := (v, x)) glaze swap (s.season w)
      (Till.of ok T.venue).exhibit hx hi]
  · intro d a b r same eq eq' _ x hx e z showing pos
    have g := T.guest d r eq
    have g' := T.venue.guest (bill_ok ok d) (same.role.symm.trans r) eq'
    refine ⟨g.tip g' same showing ?_, by rw [g.band, g'.band]⟩
    intro s hs
    have back := T.mask_back glaze d r eq showing (pos.symm ▸ hx) hs
    rw [eq, eq']
    exact glaze.nom swap d back

end Till

end

/-! ## Supplying the arch obligations -/

variable [GenericTheory] [ArcTheory] [AxK.Theory] [Cash] [House]

theorem pay : Bridge.Bay.Pay where
  ready hp h := by
    obtain ⟨_, T⟩ := Till.hire hp (Stagebill.OK.solo h)
    exact T.exhibit.rising

variable [Fit] [Iron] [Scheme]

theorem port [Forecast.Ready] : Gulf.ArcPort where
  docks hp h d X valid r := by
    obtain ⟨_, T⟩ := Till.hire hp h
    obtain ⟨i, rfl⟩ := token_of r valid
    exact T.dock d i

variable [Grain] [Peaks]

theorem hail : Wallet.ArcHail where
  hail hp h := by
    obtain ⟨_, T⟩ := Till.hire hp h
    exact T.exhibit.hail

variable [Forecast.Ready]

theorem paths [IntegrationTheory] [Rim.Fountain] : Bridge.Bay.Paths where
  ready hp h := by
    obtain ⟨_, T⟩ := Till.hire hp (Stagebill.OK.solo h)
    exact T.seam (Rim.Fountain.flows hp h)

variable [Rim.Ripple]

theorem bay : Bridge.Bay.Arc where
  ready hp h := by
    obtain ⟨_, T⟩ := Till.hire hp h
    exact T.backdrop.anchorage

theorem sidewall : ArcSide where
  position hp h := by
    obtain ⟨_, T⟩ := Till.hire hp h
    exact T.backdrop.locality

theorem funds [RimFunds] [FlySide] : ArcFunds where
  funds hp h := by
    obtain ⟨_, T⟩ := Till.hire hp h
    exact T.backdrop.funded (RimFunds.funds hp h) (FlySide.position hp h) T.hops

variable [Loom] [Bank]

theorem paid [IntegrationTheory] [Rim.Fountain] : Jetty.ArcPaid where
  paid hp h := by
    obtain ⟨_, T⟩ := Till.hire hp (Stagebill.OK.solo h)
    exact T.unloads (Rim.Fountain.flows hp h)

theorem silver [Facia] [Lock] : ArcSilver where
  refines hp h h' := by
    obtain ⟨_, T⟩ := Till.hire hp h
    exact T.silver ((Till.recover h).symm ▸ h')

end Bill

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Arch.Teal.pay
  SmoothBranching.ADS.Ext.Relay.Arch.Teal.port
  SmoothBranching.ADS.Ext.Relay.Arch.Teal.hail
  SmoothBranching.ADS.Ext.Relay.Arch.Teal.paths
  SmoothBranching.ADS.Ext.Relay.Arch.Teal.bay
  SmoothBranching.ADS.Ext.Relay.Arch.Teal.sidewall
  SmoothBranching.ADS.Ext.Relay.Arch.Teal.funds
  SmoothBranching.ADS.Ext.Relay.Arch.Teal.paid
  SmoothBranching.ADS.Ext.Relay.Arch.Teal.silver

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.Teal
