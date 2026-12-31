module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.RangeSeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Zones.Spoke
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Fee comparisons applied to sweep pose grids

Including sharp two-day comparisons for the non-exposed slots:
these can be read cheaply, even when they happen to govern the
edge of the motion zone.

1. `Tiny`: access the Wage scale information on a pose query.
2. Compare against the width stamps of the sleeves.
3. A non-round Cauchy lemma (`Grip.gain_at`), to amplify estimates
   while respecting both radial and positional precisions.
4. Compare grid motions with coarser drift controls (`Drift`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Room Room.Zones Room.CapStage Silo

section
variable [Request] [Design] [Forecast] [Block] [Zoom]

/-- Calendar arithmetic available in a pose query. -/
structure Tiny (u : Coupon) (μ : K) : Prop where
  wages : Wage.Credits u.dw u.y.slip u.z.slip
  coins : u.y.hall.Coins u.dw
  solo : u.pair = false → u.z = u.y
  slow : Price 0 μ
  hall : u.z.hall = u.y.hall

section
variable [Forecast.Ready] [Aperture] [Vista] [Bell] [Rider]
variable [AlmanacTables] [Desk] [Calendar] {p : Province}

private theorem card_day (hp : p.OK) {q : Stagebill} (hq : q.OK p) :
    Wage.Card Calendar.dw q.b.slip := by
  have := hp.compact
  rw [hq.edition.slip]
  apply Wage.card hp.main
  rcases hq.index with h|h
  · rw [h]; exact Calendar.today
  · rw [h]; exact Calendar.today.next

theorem tiny {g : Ensemble} (hp : p.OK) (hg : g.OK p) :
    Tiny g.coupon Calendar.slow := by
  have a (h : g.pair = false) := hg.solo (h ▸ rfl)
  exact {
    wages := by
      refine ⟨card_day hp hg.y, card_day hp hg.z, ?_⟩
      change g.y.b.slip = g.z.b.slip ∨ g.y.b.slip.Interlace g.z.b.slip
      cases h : g.pair
      · left; rw [a h]
      · right
        have := hp.compact
        obtain ⟨hy,hz,_⟩ := hg.pair h
        rw [hg.y.edition.slip, hg.z.edition.slip, hy, hz]
        exact Calendar.interlace hp.main Calendar.today
    coins := hg.y.hall.symm ▸ hp.conditions.coins
    solo := fun h => congrArg Stagebill.b (a h).symm
    slow := Calendar.tag_slow.price.mono (by eprice [Calendar.dw_nonneg])
    hall := hg.z.hall.trans hg.y.hall.symm
  }

end

end

/-! ## Seals for shoulder motion -/

/-- Seals of the indicated panel. -/
inductive Badge : Seal → Panel → Prop
  | wide : Badge .wide .wide
  | roost : Badge .roost .wide
  | upper : Badge .upper .upper
  | lower : Badge .lower .lower

section
variable {i : Seal} {P : Panel}

theorem badge (h : i.panel = some P) : Badge i P := by
  cases i <;> cases h <;> constructor

theorem Badge.same (h : Badge i P) : i.panel = some P := by
  cases h <;> rfl

def standard : Panel → Seal
  | .wide => .wide
  | .upper => .upper
  | .lower => .lower

theorem standard_badge (P : Panel) : Badge (standard P) P := by
  cases P <;> constructor

theorem standard_base (P : Panel) : standard P ≠ .roost := by
  cases P <;> decide

/-- Sleeve has a thin-sweep shoulder (M and P). -/
abbrev thin (r : Role) : Bool :=
  r == .mate || r == .pole

/-- Wide substitute width is used. -/
abbrev subWidth (P : Panel) (r : Role) : Bool :=
  P == .wide && thin r

/-- Sleeve contributes directly to sweep facets. -/
def owns (P : Panel) (r : Role) : Prop :=
  match P with
  | .wide => r = .bridge ∨ r = .wall
  | .upper => r = .mate ∨ r = .pole
  | .lower => r = .pole

instance (P : Panel) (r : Role) : Decidable (owns P r) := by
  unfold owns; cases P <;> exact inferInstanceAs (Decidable _)

theorem owns.rank {r} : owns P r → 6 ≤ r.rank := by
  cases P <;> cases r <;> decide

theorem owns.thin_eq {r} : owns P r → thin r = (P != .wide) := by
  cases P <;> cases r <;> decide

theorem owns.sub {r} (h : owns P r) : subWidth P r = false := by
  unfold subWidth; rw [h.thin_eq]; cases P <;> rfl

open Zinc

variable [Request] [Design] [Forecast] [Block] [Zoom]

/-- Fees attached to a panel, independent of seal. -/
def rate (u : Coupon) (P : Panel) : ℝ :=
  P.rate u.dw u.y.slip u.z.slip

def length (u : Coupon) (P : Panel) : ℝ :=
  P.length u.dw u.y.slip

def gain (u : Coupon) : Panel → ℝ
  | .wide => u.y.slip.fee.past
  | .upper => u.y.slip.fee.narrow
  | .lower => u.y.slip.fee.pole

/-- Fine rate used for probe widths (slightly below the requested
price for zone stability). -/
def gridFine (u : Coupon) : ℝ := u.y.slip.x * c 90

def motionFine (u : Coupon) : ℝ := u.y.slip.x * c 89

theorem length_eq (u : Coupon) (P : Panel) :
    length u P = Wage.sp u.dw + gain u P := by cases P <;> rfl

namespace Badge
variable (h : Badge i P) (u : Coupon) (μ : K)
include h

theorem rate_eq : i.T u = rate u P := by cases h <;> rfl

theorem grid_T :
    (i.grid u μ).T = if i = .roost then
      max (rate u P) (Wage.palm u.dw u.y.slip)
    else rate u P := by cases h <;> rfl

theorem grid_ge : rate u P ≤ (i.grid u μ).T := by
  rw [h.grid_T]; split
  · exact le_max_left ..
  · exact le_rfl

theorem cost (X : Token) :
    i.cost u μ X =
      if subWidth P X.role then u.dw * s 272 else (i.grid u μ).T := by
  cases h <;> rfl

end Badge

namespace Tiny

variable {u : Coupon} {μ : K} (h : Tiny u μ)
include h

local notation "y" => u.y.slip
local notation "z" => u.z.slip

theorem nonneg : 0 ≤ u.dw := h.wages.current.nonneg

theorem reckoned : Wage.Reckoned u.dw y z :=
  h.wages.reckoned

theorem spin : 0 ≤ Wage.sp u.dw := h.reckoned.spin

theorem fits (P : Panel) : Wage.Fits u.dw y (rate u P) (length u P) := by
  cases P
  · exact h.reckoned.A
  · exact h.reckoned.B
  · exact h.reckoned.C

theorem rate_base (P : Panel) : Wage.wide u.dw ≤ rate u P := by
  cases P
  · exact le_rfl
  · exact h.reckoned.nest
  · obtain ⟨_,_,a,b⟩ := h.reckoned.clearance.single
    exact a.trans b

theorem rate_x (P : Panel) : rate u P ≤ (y).x := by
  refine (h.fits P).length.le.trans ?_
  obtain ⟨_,a,_,b,c⟩ := h.reckoned.clearance.bound
  cases P
  · exact a
  · exact b
  · exact c

theorem gain_wide (P : Panel) : (y).fee.past ≤ gain u P := by
  obtain ⟨_,a,b,c⟩ := h.wages.current.order
  cases P
  · exact le_rfl
  · exact a.trans b
  · exact a.trans (b.trans c)

theorem palm_base : u.dw * s 372 ≤ Wage.palm u.dw y := by
  unfold Wage.palm
  split
  · exact le_rfl
  · rename_i age
    have g := h.wages.current
    eprice [g.x_base, g.wide_steep (by omega), h.nonneg]

theorem palm_x : Wage.palm u.dw y ≤ (y).x :=
  h.reckoned.clearance.bound.2.2.1

theorem spin_x : Wage.sp u.dw ≤ (y).x :=
  h.reckoned.clearance.bound.1

omit h [Block] in
theorem motion_x (u : Coupon) : u.y.slip.x ≤ motionFine u := by
  unfold motionFine; eprice [u.y.slip.pos]

theorem motion_fine : motionFine u + Wage.sp u.dw ≤ gridFine u := by
  refine (add_le_add le_rfl h.spin_x).trans ?_
  unfold motionFine gridFine
  eprice [(y).pos]

omit h [Block] in
theorem fine_Wx (u : Coupon) : gridFine u ≤ Wage.Wx u.y.slip := by
  unfold gridFine; eprice [u.y.slip.pos]

theorem motion_rate (P : Panel) : rate u P ≤ motionFine u :=
  (h.rate_x P).trans (motion_x u)

theorem grid_bound (b : Badge i P) : (i.grid u μ).T ≤ (y).x := by
  rw [b.grid_T]; split
  · exact max_le (h.rate_x P) h.palm_x
  · exact h.rate_x P

theorem day (d) : Wage.Card u.dw (u.day d).slip := by
  cases d
  · exact h.wages.current
  · exact h.wages.latest

theorem day_wide (d) : (u.day d).slip.fee.wide ≤ (z).fee.wide := by
  cases d
  · change (y).fee.wide ≤ _
    rcases h.wages.cases with e|e
    · rw [e]
    rw [← e.past_fee]
    exact h.wages.latest.order.2.1
  · exact le_rfl

private theorem narrow : (z).fee.wide ≤ (y).fee.narrow :=
  (Calendar.margin_mul h.wages.latest.wide_pos).le.trans h.wages.narrow.le

theorem upper_wide : (z).fee.wide ≤ rate u .upper :=
  le_trans (show _ ≤ 4 * (z).fee.wide by linarith only [h.wages.latest.wide_pos]) (le_max_right ..)

theorem narrow_mild (ha : (y).age = 0) : (y).fee.narrow ≤ s 292 :=
  h.wages.current.narrow_mild (ha ▸ by decide)

theorem dw_start (ha : (y).age = 0) : u.dw = 1 :=
  (h.wages.age ha).1

theorem lower_wide : (z).fee.wide ≤ rate u .lower := by
  apply h.narrow.trans
  change _ ≤ Wage.lower ..
  unfold Wage.lower
  split
  · rename_i age
    rw [h.dw_start age]
    exact (h.narrow_mild age).trans (by eprice [])
  · refine le_trans ?_ (le_max_right ..)
    have f := h.wages.current
    eprice [f.narrow_deep, f.deep_finer, f.finer_old, f.old_pos]

/-- Off the wide panel, even the latest wide width doesn't require
a finer motion than the rate. -/
theorem thick_slot (pn : P ≠ .wide) (d) : (u.day d).slip.fee.wide ≤ rate u P := by
  apply (h.day_wide d).trans
  cases P
  · contradiction
  · exact h.upper_wide
  · exact h.lower_wide

theorem dawn_top (ha : (y).age = 0) : (y).fee.narrow ≤ rate u .wide := by
  change _ ≤ Wage.wide _
  rw [h.dw_start ha]
  exact (h.narrow_mild ha).trans (by eprice [])

theorem dawn_rates (ha : (y).age = 0) : rate u .upper = rate u .wide :=
  (h.wages.age ha).2.2.2.2.1

theorem latest_pole : (z).fee.pole ≤ motionFine u := by
  refine h.reckoned.clearance.newest.2.2.2.2.1.trans ?_
  unfold motionFine
  eprice [(y).pos]

variable {r : Role} {e : K}

/-- Even the latest day's retreat has room under the motion allowance. -/
theorem stamp_fine (hs : stamp r P.top z e) : Low (motionFine u) e := by
  obtain ⟨_,_,a,b⟩ := h.wages.latest.order
  suffices Low (z).fee.pole e from this.mono h.latest_pole
  unfold stamp at hs
  split at hs
  · split at hs
    · exact hs.low.mono b
    · exact hs.low
  · exact hs.1.mono (a.trans b)

theorem stamp_thick {d} (pn : P ≠ .wide) (nt : thin r = false)
    (hs : stamp r P.top (u.day d).slip e) : Low (rate u P) e := by
  unfold stamp at hs
  unfold thin at nt
  rw [nt, ite_eq_right (by decide)] at hs
  exact hs.1.mono (h.thick_slot pn d)

/-- At the first step all upper retreats in the old day allow
both movements, upon any exposure. -/
theorem stamp_dawn_low (hp : P.top) (hs : stamp r P.top y e) : Low (y).fee.narrow e := by
  unfold stamp at hs
  rw [ite_eq_left hp] at hs
  split at hs
  · exact hs.low
  · exact hs.1.mono h.wages.current.order.2.2.1

omit h [Block] in
/-- Old retreat already suffices for the length budget. -/
theorem stamp_gain (hs : stamp r P.top y e) (own : owns P r) :
    Price (gain u P) e := by
  unfold stamp at hs
  have f := own.thin_eq
  unfold thin at f
  rw [f] at hs
  cases P
  · exact hs.2 rfl
  · exact hs.price
  · exact hs.price

end Tiny
end

/-! ## Amplifying radial grips -/

open AxK
section
variable [Zoom]

/-- Translation and radial stride both high. -/
structure Grip (σ : K) (p : ℝ) (x y : Pin) : Prop where
  high : High p (y-x)
  step : High p (stride σ x y)

namespace Grip
variable {σ : K} {p q : ℝ} {x y : Pin}

theorem pace_iff (F : Zones.Frame) :
    F.pace x y ↔ Grip F.σ F.T x y :=
  ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.high,h.step⟩⟩

theorem mono (h : Grip σ p x y) (hq : q ≤ p) : Grip σ q x y :=
  ⟨h.high.mono hq,h.step.mono hq⟩

variable [AxK.Theory]

private theorem square (x y : KV 4) (t : K) :
    srad (x + t • (y-x)) ^ 2 - srad x ^ 2 =
      t * (srad y ^ 2 - srad x ^ 2) + t * (t-1) * srad (y-x) ^ 2 := by
  simp only [srad_sq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem formula (σ : K) (x y : Pin) (t : K) :
    let z := x + t • (y-x)
    stride σ x z * (srad z.2 + srad x.2) =
      t * stride σ x y * (srad y.2 + srad x.2) +
        t * (t-1) * srad (y.2-x.2) ^ 2 / σ := by
  intro z
  have a : srad z.2 ^ 2 - srad x.2 ^ 2 = _ := square x.2 y.2 t
  change (srad z.2 - srad x.2) / σ * _ =
    t * ((srad y.2 - srad x.2) / σ) * _ + _
  rw [div_mul_eq_mul_div, mul_comm, ← sq_sub_sq, a]
  ring

private theorem amplify (hp : 0 ≤ p) (hpq : p < q) (hσ : Low p σ)
    (hx : ExactPrice 0 (srad x.2)) (hr : Price q (y-x)) (hs : Price q (stride σ x y))
    {t : K} (ht : High (p-q) t) :
    Grip σ p x (x + t • (y-x)) := by
  constructor
  · rw [add_sub_cancel_left]
    exact sub_add_cancel p q ▸ ht.smul_price hr
  let z := x + t • (y-x)
  have den : Low 0 (srad z.2 + srad x.2) := hx.low.of_abs_le <| by
    rw [abs_of_nonneg (srad_nonneg _)]
    exact (le_add_of_nonneg_left (srad_nonneg _)).trans (le_abs_self _)
  suffices hh : High p (stride σ x z * (srad z.2 + srad x.2)) by
    simpa only [sub_zero, mul_div_cancel_right₀ _ den.ne_zero] using hh.div den
  rw [formula]
  have hy : ExactPrice 0 (srad y.2) := round_disc hx (hr.snd.high (hp.trans_lt hpq))
  refine High.add ?_ ?_
  · have a := ht.mul_price hs
    rw [sub_add_cancel] at a
    exact add_zero p ▸ a.mul_price (hy.price.add hx.price)
  · have a : Price q (srad (y.2-x.2)) := price_srad_iff.mpr fun i => hr.snd.apply _
    have b := ht.price.sub (Price.one.mono (sub_nonpos.mpr hpq.le))
    rw [sq]
    exact (((ht.mul_price b).mul_price (a.mul a)).div hσ).mono (by linarith only)

/-- Cauchy improvement to any finer pace (including the radial stride test). -/
theorem gain_at [ArcTheory] {f : Pin → K}
    (hp : 0 ≤ p) (hpq : p ≤ q) (hσ : Low p σ)
    (hx : ExactPrice 0 (srad x.2)) (hf : Hol f {z | Grip σ p x z})
    (bd : ∀ z, Grip σ p x z → High p (f z - f x))
    (g : Grip σ q x y) :
    High q (f y - f x) := by
  obtain ⟨r,hr,a⟩ := g.high
  obtain ⟨s,hs,b⟩ := g.step
  let w := min r s
  have hw : q < w := lt_min hr hs
  have pw := hpq.trans_lt hw
  let z := fun t : K => x + t • (y-x)
  have move : ∀ t ∈ disc (p-w) 0, Grip σ p x (z t) := by
    intro t ht
    exact amplify hp pw hσ hx (a.mono (min_le_left ..)) (b.mono (min_le_right ..))
      ((sub_zero t) ▸ (show High _ (t-0) from ht))
  have cz : Hol (fun t => f (z t) - f x) (disc (p-w) 0) :=
    (hf.comp ((Hol.const x).add (Hol.id.smul (Hol.const _))) (fun _ h => move _ h)).sub
      (Hol.const _)
  have e : Price 0 ((1 : K)-0) := by rw [sub_zero]; exact Price.one
  have c := ArcTheory.price_sub_disc cz (fun t ht => (bd _ (move _ ht)).price)
    (e.high (sub_neg.mpr pw)) (mem_disc_self ..) e
  simp only [z, one_smul, add_sub_cancel, zero_smul, add_zero, sub_self, sub_zero,
    sub_sub_cancel] at c
  exact c.high hw

end Grip
end

/-! ## Grid comparisons -/

theorem breeze_equivalence [Zoom] (b : Breeze) (F : Zones.Frame) :
    Equivalence (b.wind F) := by
  -- Same calculation as Facing's broad equivalence; here needed without a Face.
  refine ⟨fun x => ?_, ?_, ?_⟩
  · simp only [Breeze.wind, stride, sub_self, mul_zero, zero_div, High.zero, and_self]
  · rintro _ _ ⟨a,b,c,d,e⟩
    refine ⟨high_rev a, ?_, high_rev c, high_rev d, ?_⟩
    · simpa only [← mul_neg, neg_sub] using b.neg
    · simpa only [stride, ← neg_div, neg_sub] using e.neg
  · rintro _ _ _ ⟨a,b,c,d,e⟩ ⟨a',b',c',d',e'⟩
    refine ⟨high_follow a a', ?_, high_follow c c', high_follow d d', ?_⟩
    · simpa only [← mul_add, sub_add_sub_cancel] using b'.add b
    · simpa only [stride, ← add_div, sub_add_sub_cancel] using e'.add e

variable [Request] [Design] [Forecast] [Block] [Zoom]
variable {u : Coupon} {μ : K} {i : Seal} {P : Panel} {x y : Pin}

theorem grid_equivalence (i : Seal) (u : Coupon) (μ : K) :
    Equivalence (i.grid u μ).near := by
  unfold Seal.grid
  split
  · exact breeze_equivalence ..
  · exact ⟨Frame.pace.refl _,Frame.pace.symm,Frame.pace.trans⟩

theorem Badge.near (b : Badge i P) (base : i ≠ .roost) :
    (i.grid u μ).near x y ↔ Grip u.y.hall.s (rate u P) x y := by
  rw [← b.rate_eq]
  unfold Seal.grid
  rw [ite_eq_right (mt beq_iff_eq.mp base)]
  exact Grip.pace_iff _

theorem near_base :
    ((standard P).grid u μ).near x y ↔ Grip u.y.hall.s (rate u P) x y :=
  (standard_badge _).near (standard_base _)

def coarse (u : Coupon) : ℝ := u.dw * s 272

/-- Consequences common to all grids, and also to daybreak clearance.
Time and spectator value need not be small displacements. -/
structure Drift (u : Coupon) (x y : Pin) : Prop where
  ray : High (coarse u) (ray y.2 - ray x.2)
  rad : High (coarse u) (u.y.hall.R y.2 - u.y.hall.R x.2)

namespace Tiny
variable (h : Tiny u μ)
include h

theorem sigma : ExactPrice (Wage.sp u.dw) u.y.hall.s :=
  ⟨h.coins.s.price,h.coins.s.low⟩

theorem sig_price : Price 0 u.y.hall.s :=
  h.sigma.price.mono h.spin

theorem coarse_nn : 0 ≤ coarse u := by
  unfold coarse; eprice [h.nonneg]

theorem coarse_rate (P : Panel) : coarse u ≤ rate u P := by
  refine le_trans ?_ (h.rate_base P)
  unfold coarse; eprice [h.nonneg]

theorem rate_nn (P : Panel) : 0 ≤ rate u P :=
  h.coarse_nn.trans (h.coarse_rate P)

theorem coarse_grid (b : Badge i P) : coarse u ≤ (i.grid u μ).T :=
  (h.coarse_rate P).trans (b.grid_ge u μ)

theorem coarse_palm : coarse u ≤ Wage.palm u.dw u.y.slip := by
  refine le_trans ?_ h.palm_base
  unfold coarse; eprice [h.nonneg]

open Zinc in
theorem coarse_cost (b : Badge i P) (X : Token) : coarse u ≤ i.cost u μ X := by
  rw [b.cost]; split
  · exact le_rfl
  · exact h.coarse_grid b

variable [AxK.Theory]

theorem fine_grip (hr : High (gridFine u) (y-x)) : Grip u.y.hall.s (motionFine u) x y :=
  (Grip.pace_iff ⟨_,_⟩).mp (Frame.pace.fine h.spin h.sigma.low h.motion_fine hr)

variable [ArcTheory]

theorem grip_grid (b : Badge i P)
    (hx : Low 0 (srad x.2)) (hr : Grip u.y.hall.s (i.grid u μ).T x y) :
    (i.grid u μ).near x y := by
  by_cases a : i = .roost
  · have f := h.coarse_nn.trans (h.coarse_grid b)
    have r := ray_high hx f hr.high.snd
    subst i
    have k : Wage.palm u.dw u.y.slip ≤ (Seal.roost.grid u μ).T :=
      le_max_right _ _
    have g := hr.high.mono k
    have v := h.slow.mul_high (g.snd.apply 0)
    rw [zero_add] at v
    exact ⟨g.fst,v,r.mono k,r.apply 3,hr.step⟩
  · exact (b.near a).mpr (hr.mono (b.grid_ge u μ))

theorem fine_grid (b : Badge i P) (hx : Low 0 (srad x.2))
    (hr : High (gridFine u) (y-x)) : (i.grid u μ).near x y :=
  h.grip_grid b hx ((h.fine_grip hr).mono ((h.grid_bound b).trans (motion_x _)))

theorem grid_neighborhood (b : Badge i P) (hx : Low 0 (srad x.2)) :
    {y | (i.grid u μ).near x y} ∈ nhdsZ x := by
  exact ⟨_,fun _ hy => h.fine_grid b hx hy⟩

omit h [ArcTheory] [AxK.Theory] [Block] in
theorem stride_eq : stride u.y.hall.s x y = u.y.hall.R y.2 - u.y.hall.R x.2 := by
  unfold Hall.R
  rw [← sub_div, sub_sub_sub_cancel_right]
  rfl

theorem drift (b : Badge i P) (hx : Low 0 (srad x.2)) (m : (i.grid u μ).near x y) :
    Drift u x y := by
  by_cases a : i = .roost
  · subst i
    refine ⟨m.2.2.1.mono h.coarse_palm, ?_⟩
    rw [← stride_eq]
    exact m.2.2.2.2.mono (h.coarse_grid b)
  · have g := ((b.near a).mp m).mono (h.coarse_rate _)
    exact ⟨ray_high hx h.coarse_nn g.high.snd, stride_eq ▸ g.step⟩

end Tiny

namespace Drift

theorem rad_diff (d : Drift u x y) (h : Tiny u μ) :
    High (coarse u) (srad y.2 - srad x.2) := by
  have e := d.rad
  rw [← Tiny.stride_eq] at e
  change High (coarse u) (radius _ - radius _)
  simpa only [stride, add_zero, div_mul_cancel₀ _ h.sigma.low.ne_zero] using
    e.mul_price h.sig_price

theorem halo (d : Drift u x y) (h : Tiny u μ) :
    High 0 (srad y.2 - srad x.2) :=
  (d.rad_diff h).mono h.coarse_nn

theorem round (d : Drift u x y) (h : Tiny u μ)
    (hx : ExactPrice 0 (srad x.2)) : ExactPrice 0 (srad y.2) := by
  rw [← sub_add_cancel (srad y.2) (srad x.2), add_comm]
  exact hx.add (d.halo h)

variable [AxK.Theory]

omit [Request] [Design] [Forecast] [Block] in
theorem spatial_shift {x y : Loc K} {p : ℝ}
    (hx : ExactPrice 0 (srad x)) (hy : 0 < srad y)
    (hr : High p (srad y - srad x)) (hd : High p (Zones.ray y - Zones.ray x)) :
    High p (ksp y - ksp x) := by
  have hr' : High p (sdir y - sdir x) := by
    rw [← ray_ksp, ← ray_ksp]
    obtain ⟨q,a,b⟩ := hd
    exact ⟨q,a,fun i => b.apply i.succ⟩
  have cr : Price 0 (sdir y) := ray_ksp y ▸
    (show Price 0 (ksp (Zones.ray y)) from fun i => (price_ray y).apply i.succ)
  have h₁ := hr.smul_price cr
  have h₂ := hx.price.smul_high hr'
  rw [add_zero, sub_smul] at h₁
  rw [zero_add, smul_sub] at h₂
  have h₃ := h₁.add h₂
  rw [sub_add_sub_cancel, radius_dir hy, radius_dir (round_pos hx.low)] at h₃
  exact h₃

theorem spatial (d : Drift u x y) (h : Tiny u μ)
    (hx : ExactPrice 0 (srad x.2)) : High (coarse u) (ksp y.2 - ksp x.2) :=
  spatial_shift hx (round_pos (d.round h hx).low) (d.rad_diff h) d.ray

end Drift

open Zinc

/-- The common anchor query of the seals with one badge. -/
def query (P : Panel) (x : Pin) : Query :=
  ⟨true,9,P == .wide,false,x⟩

omit [Request] [Design] [Forecast] [Block] in
theorem Badge.query_eq (b : Badge i P) (x : Pin) : i.query x = query P x := by
  cases b <;> rfl

theorem Tiny.gamma_stamp (h : Tiny u μ) : Calendar.Stamp (coarse u) (gamma u.y.hall) :=
  h.coins.d.pow _

theorem Drift.nudge [GenericAPI.SizeTheory] [AxK.Theory]
    (d : Drift u x y) (h : Tiny u μ) (hx : ExactPrice 0 (srad x.2)) (P : Panel) :
    y ∈ nudge u.y.hall (query P x) := by
  have w := h.coins.d.pow (s 255)
  have wl : Low (coarse u) (u.y.hall.d ^ s 255) :=
    w.low.mono (by unfold coarse; eprice [h.nonneg])
  have cut {z} (hz : High (coarse u) z) : |z| ≤ u.y.hall.d ^ s 255 :=
    (hz.abs_lt wl).le.trans_eq (abs_of_pos w.pos)
  exact .inr (.inr ⟨rfl,
    (le_abs_self _).trans (cut (Cart.high_size.mpr (d.spatial h hx))),
    cut d.rad⟩)

namespace Drift

theorem keep_belt {a} (d : Drift u x y) (h : Tiny u μ) (hx : belt a x.2) : belt a y.2 := by
  apply capped.high hx
  apply (d.halo h).of_abs_le
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq
    (congrArg abs (sub_sub_sub_cancel_right ..))

private theorem crown_le {a b : K} (h : Tiny u μ)
    (hd : High (coarse u) (b-a)) (hc : capped (|a| / (u.y.hall.d ^ s 270)) 1) :
    capped (|b| / (u.y.hall.d ^ s 270)) 1 := by
  have wl : Low (coarse u) (u.y.hall.d ^ s 270) :=
    (h.coins.d.pow _).low.mono (by unfold coarse; eprice [h.nonneg])
  apply hc.high
  rw [← sub_div]
  exact sub_self (coarse u) ▸
    (hd.of_abs_le (abs_abs_sub_abs_le_abs_sub _ _)).div wl

theorem keep_crown (d : Drift u x y) (h : Tiny u μ)
    (hx : x.2 ∈ Panel.crown u.y.hall) : y.2 ∈ Panel.crown u.y.hall :=
  ⟨crown_le h (d.ray.apply 3) hx.1,
   crown_le h (by rw [sub_sub_sub_cancel_right]; exact d.rad) hx.2⟩

variable [Grain] [AxK.Theory]

theorem keep_hood {a} (d : Drift u x y) (h : Tiny u μ)
    (hx : hood p a x.2) : hood p a y.2 := by
  apply capped.high hx
  unfold CapStage.lat
  rw [← sub_div, sub_sub_sub_cancel_left, sq_sub_sq]
  have r : Price 0 (sdir x.2 2 + sdir y.2 2) :=
    ((price_ray x.2).apply 3).add ((price_ray y.2).apply 3)
  have v : High 0 (sdir x.2 2 - sdir y.2 2) :=
    high_rev ((d.ray.apply 3).mono h.coarse_nn)
  have low : Low 0 (p ^ 2) := by
    unfold p; rw [← map_pow]
    exact (ExactPrice.real (pow_ne_zero 2 Grain.pos.ne')).low
  simpa only [add_zero, sub_zero] using (r.mul_high v).div low

theorem keep_pouch (d : Drift u x y) (h : Tiny u μ) (hx : x.2 ∈ P.pouch Grain.p) :
    y.2 ∈ P.pouch Grain.p :=
  ⟨d.keep_belt h hx.1, fun l => d.keep_hood h (hx.2 l)⟩

end Drift

omit [Request] [Design] [Forecast] [Block] [Zoom] in
theorem Badge.exposed (b : Badge i P) : i.exposed := by cases b <;> rfl

section

variable [Grain]

/-- Pose access appropriate to this panel in the sweep. -/
def Licensed (u : Coupon) (μ : K) (P : Panel) : Prop :=
  if P = .lower then u.Lower else u.Upper μ

theorem Badge.licensed (b : Badge i P) (h : i.earned u μ) : Licensed u μ P := by
  cases b
  · exact h
  · exact h.1
  · exact h
  · exact h

theorem Licensed.standard_claim (h : Licensed u μ P) : (standard P).earned u μ := by
  cases P <;> exact h

variable [Loom] [Facia]

theorem frame_rate : (u.face μ P).frame.T = rate u P := rfl

theorem standard_pace :
    ((standard P).grid u μ).near x y ↔ (u.face μ P).frame.pace x y :=
  near_base.trans (Grip.pace_iff (u.face μ P).frame).symm

theorem standard_T : ((standard P).grid u μ).T = (u.face μ P).frame.T := by
  rw [(standard_badge P).grid_T, ite_eq_right (standard_base _)]
  rfl

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax
