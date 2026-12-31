module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.RangeAtlas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax.Gauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.RangePalette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wallet.FacetClasp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver

/-!
# Sweeping at one panel

Where to charge; prices in a triggered sleeve; their use over
the region where our sweep is to be evaluated. This file includes
comparisons of sweeps as the region shrinks and the day advances.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped KSolve

/-!
## Where to charge

Smallness and clearance estimates for addresses over the lower and upper sides.
On top, the address is above the shelf (peak up to clearance); below, the
address is sheltered from it by the separator. At late years the clearances
need not be infinitesimal: we keep strict inequalities to leave room for
drifts in both coordinates (angle and radius).
-/

section

open ZoomCalc Room Room.Zones Room.CapStage Zinc AxK

variable [Zoom]

section

variable {x : KV 4} {a b : ℝ}

theorem belt_mono (ha : belt a x) (hab : a ≤ b) : belt b x :=
  capped.mono ha hab

theorem hood_mono {p'} (ha : hood p' a x) (ha0 : 0 ≤ a) (hab : a ≤ b) : hood p' b x :=
  capped.mono ha (pow_le_pow_left₀ ha0 hab 2)

/-- Enough room to use point formulas for latitude. -/
abbrev shell (x : KV 4) : Prop :=
  |srad x - 3| ≤ 0.45

theorem real_decimal (m : ℕ) (b' : Bool) (e : ℕ) :
    K.real (OfScientific.ofScientific m b' e) = OfScientific.ofScientific m b' e :=
  map_nnratCast K.real (OfScientific.ofScientific m b' e)

theorem belt_shell (hx : belt 0.385 x) : shell x := by
  simpa only [real_decimal] using (capped.strict (b := 0.45) hx (by norm_num)).le

theorem shell.radius (hx : shell x) : 2 ≤ srad x ∧ srad x ≤ 4 := by ksolve [hx]

theorem shell.round (hx : shell x) : ExactPrice 0 (srad x) :=
  round_bounds hx.radius.1 hx.radius.2

theorem shell.lat (hx : shell x) : Zinc.lat x = ray x 3 := by
  rw [Zinc.lat, max_eq_right (show 2 ≤ Hall.radius x from hx.radius.1), div_eq_mul_inv, mul_comm]
  rfl

variable [Grain]

/-- Crude bounds leaving room for comparisons with infinitesimal steps. -/
theorem grain_pos : 0 < p := by
  simpa only [map_zero] using K.real_strictMono Grain.pos

theorem ep_bound : ep ∈ Set.Ioc 0 1e-6 := by
  constructor
  · simpa only [map_zero] using K.real_strictMono Grain.ep_pos
  · have le : Grain.p ≤ 1e-6 := Grain.tiny.trans (by norm_num)
    have le' : Grain.ep ≤ 1e-6 := by
      refine (mul_le_of_le_one_left Grain.pos.le ?_).trans le
      exact Real.sqrt_le_one.mpr (le.trans (by norm_num))
    simpa only [real_decimal] using K.real_strictMono.monotone le'

end

variable [Request] [Design] [Forecast] [Block] [Grain] [Peaks]

/-- Bounds and facts about the separator. -/
structure Shelf (u : Coupon) (μ : K) : Prop extends Tiny u μ where
  small : u.y.hall.d ≤ 1e-6
  spin_small : u.y.hall.s ≤ 1e-6
  grain : u.y.hall.d ≤ p^30/1000
  far {x} : 0.1 ≤ u.y.hall.R x → far u.y.hall x
  cut_le (x) : cut x ≤ peak x - p^30
  cut_ge (x) : 0.116 - 0.32 * ep ≤ cut x
  cut_delta {x y} : High 0 (Zinc.lat y - Zinc.lat x) → High 0 (cut y - cut x)
  hood_iff {a x} : shell x → 0 ≤ a → (hood p a x ↔ capped (Zinc.u x) a)
  flat {x} : shell x → Zinc.u x ≤ 0.39 → cut x = 0.116 - 0.32*ep

namespace Shelf

variable {c : Coupon} {μ : K} (h : Shelf c μ)
include h

local notation "H" => c.y.hall

theorem spin_pos : 0 < (H).s := h.coins.s.pos

theorem dial : 0 < (H).d ∧ (H).d ≤ 0.5 :=
  ⟨h.coins.d.pos, h.small.trans (by norm_num)⟩

theorem belt_located {X x} (hx : Settled H X x) : belt 0.01 x := by
  have hlo : 0.001 ≤ (srad x - 3) / (H).s := hx.annulus.1
  have hhi : (srad x - 3) / (H).s ≤ 0.8 := hx.annulus.2
  apply capped.of_le
  rw [real_decimal]
  ksolve [hlo, hhi, h.spin_pos, h.spin_small]

theorem power {q} (hq : Slot.Valid q) : (H).d ^ s q ≤ (H).d :=
  pow_le_of_le_one h.dial.1.le (h.dial.2.trans (by norm_num)) (s_pos hq).ne'

theorem gamma_le : gamma H ≤ p^30/1000 :=
  (h.power (q := 272) (by decide)).trans h.grain

theorem clearance : (H).d ^ s 271.7 ≤ p^30/1000 :=
  (h.power (q := 271.7) (by decide +kernel)).trans h.grain

theorem cut_high (x) : 0.115 ≤ cut x := by
  ksolve [h.cut_ge x, ep_bound.2]

variable {x : KV 4} {P : Panel}

theorem align (hs : side H P x) (hc : sideClear H P x) : crown H x ↔ P.top := by
  by_cases hp : P = .lower
  · rw [sideClear, ite_eq_left hp] at hc
    have hw : ¬crown H x := by
      unfold Zinc.crown
      ksolve [hc, h.gamma_le, h.toTiny.gamma_stamp.pos]
    rw [hp]
    exact iff_of_false hw (by decide)
  · rw [side, ite_eq_right hp] at hs
    have hw : crown H x := by
      unfold Zinc.crown
      ksolve [hs, h.toTiny.gamma_stamp.pos]
    exact iff_of_true hw (by cases P; rfl; rfl; contradiction)

theorem keep_side {x y : Pin} (hx : shell x.2) (hy : shell y.2)
    (d : Drift c x y) (hc : sideClear H P x.2) : side H P y.2 := by
  have cut_d : High 0 (cut y.2 - cut x.2) := by
    apply h.cut_delta
    rw [hx.lat, hy.lat]
    exact (d.ray.mono h.toTiny.coarse_nn).apply 3
  have low : Low 0 (p^30/2) := by
    rw [p, ← map_pow, ← map_ofNat K.real 2, ← map_div₀]
    exact (ExactPrice.real (div_ne_zero (pow_ne_zero _ Grain.pos.ne') (by norm_num))).low
  have gap := (cut_d.sub (d.rad.mono h.toTiny.coarse_nn)).abs_lt low
  rw [abs_of_pos (div_pos (pow_pos grain_pos _) (by norm_num))] at gap
  unfold side
  split
  · rename_i hp; rw [sideClear, ite_eq_left hp] at hc
    ksolve [hc, gap]
  · rename_i hp; rw [sideClear, ite_eq_right hp] at hc
    ksolve [hc, gap, h.clearance, h.cut_le x.2]

theorem above (hx : side H P x) (hp : P.top) : 0.115 ≤ (H).R x := by
  have ne : P ≠ .lower := by rintro rfl; contradiction
  rw [side, ite_eq_right ne] at hx
  exact (h.cut_high _).trans hx

end Shelf

/-! ## Slopes

The following addresses are usable for a radial crossing test once the
markings are low enough to trigger the slots' replies.
-/

structure Slope (c : Coupon) (P : Panel) (x : Pin) : Prop where
  shell : shell x.2
  side : side c.y.hall P x.2
  lower : P = .lower → trough c.y.hall x.2

/-- Geometry guarantee for exposure to a precise marking. -/
structure Guarded (c : Coupon) (P : Panel) (x : KV 4) : Prop where
  belt : belt 0.28 x
  lower : P = .lower → hood p 0.35 x ∧ 0.116 - 0.60*ep ≤ c.y.hall.R x

section
variable {c : Coupon} {μ : K} {P : Panel}

section
omit [Block] [Peaks]

theorem Guarded.shell {x} (g : Guarded c P x) : shell x :=
  belt_shell (belt_mono g.belt (by norm_num))

theorem Guarded.pouch {x} (g : Guarded c P x) : x ∈ P.pouch Grain.p :=
  ⟨g.belt, fun hp => hood_mono (g.lower hp).1 (by norm_num) (by norm_num)⟩

end

theorem Shelf.polar {x} (h : Shelf c μ) (hx : shell x)
    (hu : hood p 0.67 x) : Zinc.polar x := by
  have hu' := (h.hood_iff hx (a := 0.67) (by norm_num)).mp hu
  refine ⟨hx, ?_⟩
  simpa only [real_decimal] using hu' 0.68 (by norm_num)

theorem Shelf.u_le {x} (h : Shelf c μ) (hx : shell x) (hu : hood p 0.35 x) : u x ≤ 0.39 := by
  have hu' := (h.hood_iff hx (a := 0.35) (by norm_num)).mp hu
  simpa only [real_decimal] using hu' 0.39 (by norm_num)

omit [Block] in
theorem Slope.lower_polar {x} (s : Slope c P x) (hp : P = .lower) : Zinc.polar x.2 :=
  ⟨s.shell, (s.lower hp).2.trans (by norm_num)⟩

theorem Shelf.slope {x} (h : Shelf c μ) (hx : shell x.2) (hs : side c.y.hall P x.2)
    (hl : P = .lower → u x.2 ≤ 0.39 ∧ 0.116 - 0.61*ep ≤ c.y.hall.R x.2) :
    Slope c P x := by
  refine ⟨hx, hs, fun hp => ?_⟩
  obtain ⟨hu, hlo⟩ := hl hp
  rw [side, ite_eq_left hp, h.flat hx hu] at hs
  exact ⟨⟨hlo, hs⟩, hu⟩

theorem Guarded.slope (h : Shelf c μ) {x : Pin} (hs : side c.y.hall P x.2)
    (g : Guarded c P x.2) : Slope c P x := by
  apply h.slope g.shell hs
  intro hp
  exact ⟨h.u_le g.shell (g.lower hp).1, by ksolve [(g.lower hp).2, ep_bound.1]⟩

theorem Slope.high {x} (s : Slope c P x) (h : Shelf c μ) : 0.113 < c.y.hall.R x.2 := by
  by_cases hp : P = .lower
  · ksolve [(s.lower hp).1.1, ep_bound.2]
  · exact lt_of_lt_of_le (by norm_num) (h.above s.side (by cases P <;> first | rfl | contradiction))

theorem Slope.far {x} (s : Slope c P x) (h : Shelf c μ) : far c.y.hall x.2 :=
  h.far (le_trans (by norm_num) (s.high h).le)
end

/-! ## Radial motion

Parametrize by *signed* change in scaled radius, positive outwards
(on lower, "out" means decreasing radius).
-/

abbrev bearing (P : Panel) : K := Radial.side P.top
abbrev sprint (c : Coupon) (P : Panel) : K := bearing P * c.y.hall.s
def scroll (c : Coupon) (P : Panel) (x : Pin) (t : K) : Pin :=
  Radial.shifted x (sprint c P * t)

/-- All addresses along this segment are geometrically usable. -/
structure Corridor (c : Coupon) (P : Panel) (x : Pin) (t : K) : Prop where
  nonneg : 0 ≤ t
  step {v} : v ∈ Set.Icc 0 t → StepTo x.2 (sprint c P * v)
  slope {v} : v ∈ Set.Icc 0 t → Slope c P (scroll c P x v)

variable {c : Coupon} {μ : K} {P : Panel} {x : Pin} {t v : K}

section
omit [Block] [Grain] [Peaks]

theorem scroll_zero : scroll c P x 0 = x := by
  rw [scroll, mul_zero, shifted_zero]

theorem scroll_points (step : StepTo x.2 (sprint c P * t)) :
    ray (scroll c P x t).2 = ray x.2 := step.points

omit [Request] [Design] [Forecast] in
theorem bearing_eq (P : Panel) : bearing P = if P = .lower then -1 else 1 := by
  cases P <;> rfl

end

omit [Block] in
theorem Corridor.mono (h : Corridor c P x t) (hv : v ∈ Set.Icc 0 t) :
    Corridor c P x v :=
  have sub := Set.Icc_subset_Icc (le_refl 0) hv.2
  ⟨hv.1, fun hw => h.step (sub hw), fun hw => h.slope (sub hw)⟩

namespace Shelf

variable (h : Shelf c μ)
include h

theorem scroll_rad (step : StepTo x.2 (sprint c P * t)) :
    c.y.hall.R (scroll c P x t).2 - c.y.hall.R x.2 = bearing P * t := by
  change (srad (slid x.2 _) - 3) / _ - (srad x.2 - 3) / _ = _
  rw [← sub_div, div_eq_iff h.spin_pos.ne', step.rad, sprint]
  ring

theorem corridor (hx : shell x.2) (hs : side c.y.hall P x.2)
    (ht : 0 ≤ t) (step : StepTo x.2 (sprint c P * t)) (hy : shell (scroll c P x t).2)
    (hl : P = .lower → u x.2 ≤ 0.39 ∧
      0.116 - 0.61*ep ≤ c.y.hall.R (scroll c P x t).2) :
    Corridor c P x t := by
  have bound {v} (hv : v ∈ Set.Icc 0 t) :
      |srad x.2 + sprint c P * v - 3| ≤ 0.45 := by
    change |srad (slid x.2 _) - 3| ≤ _ at hy
    rw [step.rad] at hy
    rcases le_total 0 (sprint c P) with h' | h' <;>
      ksolve [hx, hy, hv.1, hv.2, h']
  have step' {v} (hv : v ∈ Set.Icc 0 t) : StepTo x.2 (sprint c P * v) :=
    ⟨step.src, by ksolve [bound hv]⟩
  refine ⟨ht, step', fun {v} hv => ?_⟩
  have sh : shell (scroll c P x v).2 := by
    change |srad (slid x.2 _) - 3| ≤ _
    rw [(step' hv).rad]; exact bound hv
  have move := h.scroll_rad (step' hv)
  rw [bearing_eq] at move
  refine h.slope sh ?_ ?_
  · have eql : Zinc.lat (scroll c P x v).2 = Zinc.lat x.2 := by
      rw [sh.lat, hx.lat, scroll_points (step' hv)]
    have eqc : cut (scroll c P x v).2 = cut x.2 := by rw [cut, cut, eql]
    unfold side at *
    rw [eqc]
    by_cases hp : P = .lower <;>
      simp only [hp, ite_true, ite_false] at move hs ⊢ <;>
      ksolve [hs, move, hv.1]
  · intro hp
    have m := h.scroll_rad step
    rw [bearing_eq, ite_eq_left hp] at m
    rw [ite_eq_left hp] at move
    constructor
    · rw [u, scroll_points (step' hv)]; exact (hl hp).1
    · ksolve [(hl hp).2, move, m, hv.2]

local notation "σ" => c.y.hall.s

theorem scroll_phys (r : K) :
    scroll c P x (r/σ) = Radial.shifted x (Radial.side P.top * r) := by
  rw [scroll, sprint, mul_assoc, mul_div_cancel₀ _ h.spin_pos.ne']

theorem from_belt (hx : Radial.Belt x) (hs : side c.y.hall P x.2)
    {r} (hr : r ∈ Set.Icc (0 : K) 1)
    (g : Guarded c P (Radial.shifted x (Radial.side P.top * r)).2) :
    Corridor c P x (r/σ) := by
  rw [← h.scroll_phys] at g
  have sh : shell x.2 := by
    change 2.6 ≤ srad x.2 ∧ srad x.2 ≤ 3.4 at hx
    ksolve [hx]
  have step : StepTo x.2 (sprint c P * (r/σ)) := by
    rw [sprint, mul_assoc, mul_div_cancel₀ _ h.spin_pos.ne', bearing_eq]
    split <;> constructor <;> ksolve [sh, hr.1, hr.2]
  apply h.corridor sh hs (div_nonneg hr.1 h.spin_pos.le) step g.shell
  intro hp
  constructor
  · have ub := h.u_le g.shell (g.lower hp).1
    rw [u, scroll_points step] at ub
    exact ub
  · ksolve [(g.lower hp).2, ep_bound.1]

end Shelf

/-- Go this far along a radial line as a test. High enough to keep the
geometry, but not so high as to have an exposure's full clearance price. -/
def trial (c : Coupon) : K := mon ((coarse c + gain c .wide)/2)

omit [Grain] [Peaks] in
theorem trial_pos : 0 < trial c := mon_pos _

omit [Request] [Design] [Forecast] [Block] [Grain] [Peaks] in
theorem price_bearing (P : Panel) : Price 0 (bearing P) := by
  rw [bearing_eq]
  split
  · exact Price.one.neg
  · exact Price.one

namespace Tiny

omit [Grain] [Peaks]
variable (h : Tiny c μ)
include h

theorem gain_coarse : coarse c < gain c .wide := by
  change _ < c.y.slip.fee.past
  unfold coarse
  rcases h.nonneg.eq_or_lt with e | e
  · rw [← e, zero_mul]; exact h.wages.current.order.1
  · apply lt_of_lt_of_le _ h.wages.current.past
    refine mul_lt_mul_of_pos_left (Nat.cast_lt.mpr ?_) e
    exact (Slot.lt_step _).trans_le (s_step (by decide) (by decide) (by decide))

theorem trial_high (ht : t ∈ Set.Icc 0 (trial c)) : High (coarse c) t := by
  have hp : High (coarse c) (trial c) :=
    (Price.mon _).high (by linarith only [h.gain_coarse])
  exact hp.of_abs_le (by ksolve [ht.1, ht.2])

theorem trial_unaffordable (P : Panel) : ¬ Price (gain c P) (trial c) := by
  intro w
  have bound := w.le (ExactPrice.mon _).low
  have le : gain c .wide ≤ gain c P := h.gain_wide P
  linarith only [bound, le, h.gain_coarse]

theorem price_sprint (P : Panel) : Price (Wage.sp c.dw) (sprint c P) := by
  simpa only [zero_add] using (price_bearing P).mul h.sigma.price

end Tiny

namespace Shelf

variable (h : Shelf c μ)
include h

theorem trial_drift (step : StepTo x.2 (sprint c P * t))
    (ht : t ∈ Set.Icc 0 (trial c)) : Drift c x (scroll c P x t) := by
  constructor
  · rw [scroll_points step, sub_self]
    exact High.zero
  · rw [h.scroll_rad step]
    simpa only [zero_add] using (price_bearing P).mul_high (h.toTiny.trial_high ht)

theorem trial_corridor [AxK.Theory] (hx : Guarded c P x.2) (hs : side c.y.hall P x.2) :
    Corridor c P x (trial c) := by
  have ht : trial c ∈ Set.Icc 0 (trial c) := ⟨trial_pos.le, le_rfl⟩
  have step : StepTo x.2 (sprint c P * trial c) :=
    step_small hx.shell.round.low
      (((h.toTiny.price_sprint P).mul_high (h.toTiny.trial_high ht)).mono
        (add_nonneg h.toTiny.spin h.toTiny.coarse_nn))
  have drift := h.trial_drift step ht
  apply h.corridor hx.shell hs trial_pos.le step
  · exact belt_shell (belt_mono (drift.keep_belt h.toTiny hx.belt) (by norm_num))
  · intro hp
    refine ⟨h.u_le hx.shell (hx.lower hp).1, ?_⟩
    have low : Low 0 (ep/100) := by
      rw [ep, ← map_ofNat K.real 100, ← map_div₀]
      exact (ExactPrice.real (div_ne_zero Grain.ep_pos.ne' (by norm_num))).low
    have shift := (drift.rad.mono h.toTiny.coarse_nn).abs_lt low
    ksolve [ep_bound.1, shift, (hx.lower hp).2]

end Shelf

/-- A tolerable extra motion on the upper side at daybreak, within
the paid belt but not necessarily in-pouch. -/
structure Glow (c : Coupon) (x y : Pin) : Prop extends Drift c x y where
  belt : belt 0.385 x.2
  time : y.1 = x.1
  high : High (s 295) (y.2-x.2)
  stride : High (s 295) (c.y.hall.R y.2 - c.y.hall.R x.2)

namespace Shelf

variable (h : Shelf c μ) {y : Pin} [AxK.Theory]
include h

local notation "R" => c.y.hall.R

private theorem glow (age : c.y.slip.age = 0)
    (hx : belt 0.385 x.2) (hy : belt 0.385 y.2) (hv : y.1 = x.1)
    (ht : High (s 295) (y.2 0 - x.2 0))
    (hd : High (s 295) (ray y.2 - ray x.2))
    (hr : High (s 295) (R y.2 - R x.2)) :
    Glow c x y := by
  have le : coarse c ≤ s 295 := by
    rw [coarse, h.toTiny.dw_start age, one_mul]
    exact Nat.cast_le.mpr ((Slot.lt_step _).le.trans (s_step (by decide) (by decide) (by decide)))
  refine ⟨⟨hd.mono le, hr.mono le⟩, hx, hv, ?_, hr⟩
  change High _ ((_ - 3) / _ - (_ - 3) / _) at hr
  rw [← sub_div, sub_sub_sub_cancel_right] at hr
  have radial := hr.mul_price h.toTiny.sig_price
  rw [add_zero, div_mul_cancel₀ _ h.spin_pos.ne'] at radial
  have spatial := Drift.spatial_shift (belt_shell hx).round
    (round_pos (belt_shell hy).round.low) radial hd
  exact high_pi_iff.mpr (Fin.cases ht (fun i => spatial.apply i))

theorem glow_path (age : c.y.slip.age = 0)
    (hx : belt 0.385 x.2) (hy : belt 0.385 y.2) (hv : y.1 = x.1)
    (ht : High (s 295) (y.2 0 - x.2 0))
    (hd : High (s 295) (ray y.2 - ray x.2))
    (hr : R x.2 ≤ R y.2 ∨ High (s 295) (R y.2 - R x.2))
    (hp : P ≠ .lower) (hs : side c.y.hall P x.2) :
    ∃ t, Corridor c P x t ∧ Glow c (scroll c P x t) y := by
  have sh := belt_shell hx
  have src := round_pos sh.round.low
  rcases hr with hr | hr
  · let t := R y.2 - R x.2
    have dist : sprint c P * t = srad y.2 - srad x.2 := by
      rw [sprint, bearing_eq, ite_eq_right hp, one_mul]
      dsimp [t, Hall.R]
      rw [← sub_div, sub_sub_sub_cancel_right, mul_div_cancel₀ _ h.spin_pos.ne']
      rfl
    have step : StepTo x.2 (sprint c P * t) :=
      ⟨src, by rw [dist, add_sub_cancel]; exact round_pos (belt_shell hy).round.low⟩
    have radius : srad (scroll c P x t).2 = srad y.2 :=
      step.rad.trans (by rw [dist, add_sub_cancel])
    have b : belt 0.385 (scroll c P x t).2 := by rwa [belt, radius]
    refine ⟨t, h.corridor sh hs (sub_nonneg.mpr hr) step (belt_shell b) (by intro; contradiction),
      h.glow age b hy hv ?_ ?_ ?_⟩
    · change High _ (_ - slid _ _ 0)
      rwa [slid_time]
    · rwa [scroll_points step]
    · change High _ ((srad y.2 - 3) / _ - (srad _ - 3) / _)
      rw [radius, sub_self]
      exact High.zero
  · have step : StepTo x.2 (sprint c P * 0) := ⟨src, by rwa [mul_zero, add_zero]⟩
    refine ⟨0, h.corridor sh hs le_rfl step (by rwa [scroll_zero]) (by intro; contradiction), ?_⟩
    rw [scroll_zero]; exact h.glow age hx hy hv ht hd hr

end Shelf

section
omit [Block] [Grain] [Peaks]

/-- Velocity with respect to scaled radius (increasing away from spatial origin). -/
abbrev radial (c : Coupon) (x : Pin) : KV 4 :=
  c.y.hall.s • ray x.2

theorem scroll_der (h : StepTo x.2 (sprint c P * t)) :
    HasDifZ (scroll c P x) t 1 (bearing P • ((0, radial c (scroll c P x t)) : Pin)) := by
  rw [Prod.smul_mk, smul_zero, radial, smul_smul, scroll_points h]
  refine HasDifZ.pair (.const x.1) ?_
  have g : HasDifZ (fun t => sprint c P * t) t 1 (sprint c P) := by
    simpa only [zero_mul, mul_one, zero_add] using
      (HasDifZ.const (x := t) (v := 1) (sprint c P)).mul .id
  simpa only [smul_zero, add_zero, zero_add] using!
    (HasDifZ.const x.2).add (g.smul (.const (ray x.2)))

theorem scroll_dif [ArcTheory] {f : Pin → K} (h : StepTo x.2 (sprint c P * t))
    (hf : HolAt f (scroll c P x t)) :
    HasDifZ (fun u => f (scroll c P x u)) t 1
      (bearing P * difZ f (scroll c P x t) (0, radial c (scroll c P x t))) := by
  rw [← smul_eq_mul, ← hf.difZ_dir_smul]
  exact (scroll_der h).comp hf

theorem scroll_lifts {f : Pin → K} {U : Set K} (hf : Lifts f) :
    LiftsOn (fun v => f (scroll c P x v)) U :=
  hf.comp (.pair (.const x.1) (.add (.const x.2)
    (.smul (.mul (.const (sprint c P)) .id) (.const (ray x.2))))) (Set.mapsTo_univ _ _)

end

namespace Shelf

theorem crown_bounds (h : Shelf c μ) {x} (hx : x ∈ Panel.crown c.y.hall) :
    |ray x 3| ≤ 0.01 ∧ c.y.hall.R x ∈ Set.Icc 0.1 0.5 := by
  have nudge {z} (hz : capped (|z|/(c.y.hall.d ^ s 270)) 1) : |z| ≤ 0.01 := by
    have step := hz 2 (by norm_num)
    rw [map_ofNat, div_le_iff₀ (pow_pos h.dial.1 _)] at step
    ksolve [step, h.power (q := 270) (by decide), h.small]
  exact ⟨nudge hx.1, by constructor <;> ksolve [nudge hx.2]⟩

theorem gamma_gap (h : Shelf c μ) : gamma c.y.hall ≤ c.y.hall.d ^ s 271 :=
  pow_le_pow_of_le_one h.dial.1.le (h.dial.2.trans (by norm_num))
    ((Slot.lt_step _).le.trans (s_step (by decide) (by decide) (by decide)))

end Shelf

end

/-!
## Prices quoted by a triggered sleeve

The reasoning here is for a single sleeve brought into play by
the anchor query. We pass between Zinc tests (the slot's values,
clipped; see `Facet.Zinc`) and genuine depths. For the sweeping
geometry (`Range.Palette`) we need more than the clipped tests:
we also need slope conditions through the zones, and movements
preserving margins, even thin ones.
-/

section

open ZoomCalc Room Room.Zones Zinc

variable [Request] [Design] [Forecast] [Block] [Zoom]
variable [Grain] [Peaks] [PiecerAll] [Iron]

/-- A single live slot at the pose anchor. The upper bound uses
the active day and width test, but reading off prices and margins
will work on both days. -/
structure Quote (u : Coupon) (P : Panel) (x : Pin) (X : Token) : Prop where
  due : Due u (query P x) X
  earns : Earns u X
  align : Top u.y.hall (query P x) ↔ P.top
  bound : capped (value u X false (P == .wide) x) 12

/-- Slot's genuine reply. -/
def panelReply (u : Coupon) (P : Panel) (x : Pin) (X : Token) :=
  reply u X (query P x)

/-- Slot's panel width (possibly enlarged on the wide sweep). -/
def width (u : Coupon) (P : Panel) (x : Pin) (X : Token) (d : Bool) :=
  (panelReply u P x X).cost u.y.hall d (P == .wide)

variable {u : Coupon} {P : Panel} {x y : Pin} {X : Token}

local notation "Q" => query P x
local notation "R" => panelReply u P x X

namespace Quote

variable (q : Quote u P x X)
include q

theorem current : Current u X Q R :=
  q.earns.current q.due

theorem high : CurrentHigh u.y.hall X Q R :=
  q.earns.high q.due rfl

theorem tagged (hp : P.top) :
    (topPanel X.role).isSome ∧ (R).tag = topPanel X.role :=
  q.high.top (q.align.mpr hp)

theorem lower_role (hp : P = .lower) : X.role = .wall ∨ X.role = .pole := by
  apply q.high.polar_only
  rcases q.due.anchor.high rfl with t|⟨_, p⟩
  · exact False.elim ((show ¬P.top from hp ▸ by decide) (q.align.mp t))
  · exact p

theorem tag_spec :
    (R).tag = (if P.top then topPanel else lowerPanel) X.role := by
  split
  · exact (q.tagged ‹_›).2
  · exact q.high.lower (mt q.align.mp ‹_›)

theorem owner : (R).tag = some P ↔ owns P X.role := by
  rw [q.tag_spec]; cases P <;> cases X.role <;> decide

theorem rank : 6 ≤ X.role.rank := by
  by_cases l : P = .lower
  · rcases q.lower_role l with h|h <;> rw [h] <;> decide
  have h := (q.tagged (by cases P <;> first | rfl | contradiction)).1
  revert h; cases X.role <;> decide

/-- Outside the owning roles, either the substitute width is
used or the slot is a wide slot in a non-wide sweep. -/
theorem extra (hx : ¬owns P X.role) :
    subWidth P X.role ∨ (P ≠ .wide ∧ thin X.role = false) := by
  have lg := q.rank
  have lo := q.lower_role
  revert lg lo hx
  cases P <;> cases X.role <;> decide

theorem width_eq (d) :
    width u P x X d =
      if subWidth P X.role then (fun _ => gamma u.y.hall) else (R).E d := by
  unfold width Reply.cost
  rw [q.tag_spec]
  cases P <;> cases X.role <;> rfl

theorem real_width (ns : subWidth P X.role = false) (d) :
    width u P x X d = (R).E d := by
  rw [q.width_eq, ns, ite_eq_right (by decide)]

omit q [Grain] [Peaks] [PiecerAll] [Iron] in
theorem here : x ∈ nudge u.y.hall Q := Or.inl rfl

theorem pos (d) : 0 < (R).E d x :=
  q.current.pos d here

theorem gamma_pos : 0 < gamma u.y.hall :=
  (div_pos_iff_of_pos_right (by norm_num)).mp ((q.pos false).trans_le (q.high.width false here))

theorem width_pos (d) (hy : y ∈ nudge u.y.hall Q) :
    0 < width u P x X d y := by
  rw [q.width_eq]
  split
  · exact q.gamma_pos
  · exact q.current.pos d hy

theorem wide_valid : ((P == .wide) = true → (Q).high ∧ Top u.y.hall Q) :=
  q.due.anchor.wide

/-- Relative change of true depth, in units of the true width. -/
def Relative (r : Reply) (d : Bool) (x y : Pin) : Prop :=
  High 0 ((r.D d y - r.D d x) / (|r.D d x| + r.E d x))

def RelativeWidth (r : Reply) (d : Bool) (x y : Pin) : Prop :=
  High 0 ((r.E d y - r.E d x) / r.E d x)

/-- The relative depth condition in the latest slot suffices
for the first. -/
theorem backward (hy : y ∈ nudge u.y.hall Q)
    (wd : RelativeWidth R false x y)
    (hy' : Relative R true x y) :
    Relative R false x y := by
  cases hp : u.pair
  · obtain ⟨hD, hE⟩ := q.current.solo hp
    unfold Relative at *
    rwa [hD, hE] at hy'
  · exact Gauge.backward (q.pos _) (q.current.pos _ hy) (q.pos _) wd
      (q.current.drift hp here) (q.current.drift hp hy) (q.current.shrink hp here) hy'

/-- The converse under a flag credit. -/
theorem forward (hy : y ∈ nudge u.y.hall Q) (fl : (Iron.get u X).flag false x)
    (wd : RelativeWidth R false x y)
    (hy' : Relative R false x y) :
    Relative R true x y := by
  cases hp : u.pair
  · obtain ⟨hD, hE⟩ := q.current.solo hp
    unfold Relative at *
    rwa [hD, hE]
  · exact Gauge.forward (q.pos _) (q.current.pos _ hy) (q.pos _) wd
      (q.current.drift hp here) (q.current.drift hp hy) hy'
      (le_trans (le_mul_of_one_le_left (q.pos false).le (by norm_num))
        (q.earns.flag q.due here fl))

theorem narrowed {a : ℝ} (hu : (R).D true x / (R).E true x ≤ K.real a)
    (hp : u.pair) : capped ((R).D false x / (R).E false x) 0 :=
  Gauge.cap_zero (q.pos _) (q.pos _) (q.current.drift hp here)
    (q.current.shrink hp here) hu

theorem same (hp : u.pair = false) (d) :
    (R).D d = (R).D false ∧ (R).E d = (R).E false := by
  cases d
  · exact ⟨rfl, rfl⟩
  · exact q.current.solo hp

theorem depth_both (d) :
    (R).D d x - (R).D false x ≤ (R).E false x := by
  cases hp : u.pair
  · rw [(q.same hp d).1, sub_self]
    exact (q.pos _).le
  cases d
  · rw [sub_self]; exact (q.pos _).le
  rw [← div_le_one (q.pos false)]
  have h := (q.current.drift hp here).abs_lt (ExactPrice.one.low)
  rw [abs_one] at h
  exact (le_abs_self _).trans h.le

end Quote

variable (u P x X y)

/-- Pointwise motion payment. It suffices to pay for true relative
movement outside of the substitute width case. In that case the coarse
bound pays for the enlarged width tests by itself. -/
structure Pays : Prop where
  near : y ∈ nudge u.y.hall Q
  coarse (d) : High (coarse u) ((R).D d y - (R).D d x)
  width (d) : Quote.RelativeWidth R d x y
  relative : subWidth P X.role = false → ∀ d, Quote.Relative R d x y

variable {u P x y X}

/-- A slot in an active sweep: width stamps, glimpses, and prices. -/
structure Voice (u : Coupon) (μ : K) (P : Panel) (x : Pin) (X : Token) : Prop
    extends Tiny u μ, Quote u P x X where
  gamma_le : gamma u.y.hall ≤ u.y.hall.d ^ s 271
  seen : Gleam (standard P) u μ X P x (panelReply u P x X)

variable {μ : K}

namespace Voice

open Quote

variable (v : Voice u μ P x X)
include v

theorem light (g : owns P X.role) (d) (hd : |(R).D d x| ≤ gamma u.y.hall) :
    eye u X P d x = 1 :=
  v.seen.light (v.owner.mpr g) d (hd.trans v.gamma_le)

/-- Invisible depth cannot be thin. -/
theorem low_depth (g : owns P X.role) (d) (hd : eye u X P d x ≠ 1) :
    Low (coarse u) ((R).D d x) := by
  apply v.gamma_stamp.low.of_abs_le
  rw [abs_of_pos v.gamma_pos]
  exact (not_le.mp (mt (v.light g d) hd)).le

/-- Movement test for the zone.

On the latest day, and only on the owning sleeve when the
eye is fully open, we ask for the relative test. Then we get
payments on both days.
-/
theorem pays {i : Seal} (b : Badge i P) (f : Gleam i u μ X P x R)
    (n : y ∈ nudge u.y.hall Q) (m : (i.grid u μ).near x y)
    (test : owns P X.role → eye u X P true x = 1 → Relative R true x y) :
    Pays u P x y X := by
  have hi d := (f.ride d y m).1
  have c d := (hi d).mono (v.coarse_cost b X)
  have w d := (f.ride d y m).2.1
  refine ⟨n, c, w, ?_⟩
  intro ns d
  suffices h : Relative R true x y by
    cases d
    · exact v.backward n (w _) h
    · exact h
  by_cases g : owns P X.role
  · by_cases e : eye u X P true x = 1
    · exact test g e
    · exact Gauge.from_absolute (v.pos _) (c _) (.inl (v.low_depth g _ e))
  obtain ⟨a, s⟩ := (v.extra g).resolve_left (by rw [ns]; decide)
  have l := v.stamp_thick a s (f.stamps true)
  have j := hi true
  rw [b.cost, ns, ite_eq_right (by decide)] at j
  exact Gauge.from_absolute (v.pos _) j (.inr (l.mono (b.grid_ge u μ)))

theorem dawn (hp : P.top) (age : u.y.slip.age = 0) (solo : u.pair = false)
    (n : y ∈ nudge u.y.hall Q) (h : y.1 = x.1)
    (loc : High (s 295) (y.2 - x.2))
    (rad : High (s 295) (u.y.hall.R y.2 - u.y.hall.R x.2)) :
    Pays u P x y X := by
  obtain ⟨c, w⟩ := v.seen.dawn hp age solo y h loc rad
  have c₁ : coarse u ≤ s 295 := by
    rw [coarse, v.dw_start age, one_mul]
    exact Calendar.si_le 272 295 (by decide) (by decide) (by decide)
  refine ⟨n, ?_, ?_, ?_⟩
  · intro d
    rw [(v.same solo d).1]
    exact c.mono c₁
  · intro d
    unfold RelativeWidth
    rw [(v.same solo d).2]
    exact w
  · intro _ d
    unfold Relative
    rw [(v.same solo d).1, (v.same solo d).2]
    have low := v.stamp_dawn_low hp (v.seen.stamps false)
    exact Gauge.from_absolute (v.pos _) c
      (.inr (low.mono ((v.narrow_mild age).trans
        (Calendar.si_le 292 295 (by decide) (by decide) (by decide)))))

open AxK
variable [AxK.Theory] [ArcTheory]

/-- For a finer grip we can pay even for some of the thin slots.
This condition will be used for comparing probes and for fine-
width estimates. -/
theorem finer {t : ℝ} (ht : rate u P ≤ t) (hx : ExactPrice 0 (srad x.2))
    (g : Grip u.y.hall.s t x y)
    (own : owns P X.role) (w : Low t ((R).E true x)) :
    Relative R true x y := by
  have tag := v.owner.mpr own
  refine Gauge.from_absolute (v.pos _) ?_ (.inr w)
  apply g.gain_at (v.rate_nn _) ht (v.sigma.low.mono (v.fits _).pace) hx
  · exact (v.seen.patch tag true).1.mono (fun _ h => near_base.mpr h)
  · intro z hz
    have f := (v.seen.ride true z (near_base.mpr hz)).1
    have b := standard_badge P
    rw [b.cost, own.sub, ite_eq_right (by decide), b.grid_T, ite_eq_right (standard_base _)] at f
    exact f

theorem fine (hx : ExactPrice 0 (srad x.2)) (hi : High (gridFine u) (y-x))
    (own : owns P X.role) :
    Relative R true x y :=
  v.finer (v.motion_rate _) hx (v.fine_grip hi) own (v.stamp_fine (v.seen.stamps true))

end Voice

/-! ## Slope tests at the quote -/

namespace Quote

variable (q : Quote u P x X)
include q

theorem radial (ht : P = .lower → trough u.y.hall x.2)
    (d) {a} (ha : a ∈ heights) :
    let z := (R).slope d a x (u.y.hall.s • ray x.2)
    Radial.side P.top * z < 0 ∧ Low 0 z := by
  by_cases h : P.top
  · obtain ⟨s, t⟩ := q.high.falling d (q.align.mpr h) ha
    refine ⟨?_, t⟩
    rw [h]
    exact mul_neg_of_pos_of_neg (show (0 : K)<1 from zero_lt_one) s
  · have p : P = .lower := by cases P <;> first | rfl | exact (h rfl).elim
    obtain ⟨s, t⟩ := q.high.rising d rfl (mt q.align.mp h) (ht p) ha
    refine ⟨?_, t⟩
    rw [show P.top = false from p ▸ rfl]
    exact mul_neg_of_neg_of_pos (show (-1 : K)<0 from neg_one_lt_zero) s

theorem depth_hol (d) : HolAt ((R).D d) x :=
  q.current.depth d here

variable [ArcTheory]

theorem depth_has (d) (v : Loc K) :
    HasDifZ ((R).D d) x (0, v) ((R).slope d 0 x v) := by
  have h : (R).Z d 0 = (R).D d := by
    funext; rw [Reply.Z, zero_mul, sub_zero]
  rw [Reply.slope, h]
  exact (q.depth_hol d).hasDifZ _

/-- Compare through a local re-read of the same depth (for
instance by a Facet at exposure). -/
theorem depth_drate {D : Pin → K} {d} (he : D =ᶠ[nhdsZ x] (R).D d) (v : Loc K) :
    drate D x v = (R).slope d 0 x v := by
  have w : HasDifZ (fun y => (x.1, y)) x.2 v (0, v) :=
    (HasDifZ.const _).pair HasDifZ.id
  have h : HolAt D x := (q.depth_hol d).congr he.symm
  have e := HolAt.hasDifZ_comp (g := D) (f := fun y => (x.1, y)) (x := x.2) h w
  exact e.difZ.trans ((q.depth_has d v).congr he.symm).difZ

theorem depth_spin {D : Pin → K} {d} (he : D =ᶠ[nhdsZ x] (R).D d)
    (a : K) (v : Loc K) :
    a * drate D x v = (R).slope d 0 x (a • v) := by
  rw [q.depth_drate he]
  have h := (q.depth_has d v).dir_smul a
  rw [Prod.smul_mk, smul_zero] at h
  exact h.difZ.symm.trans (q.depth_has d _).difZ

/-- Read the radial motion through local depth. -/
theorem depth_radial (ht : P = .lower → trough u.y.hall x.2)
    {D : Pin → K} {d} (he : D =ᶠ[nhdsZ x] (R).D d) (hs : 0 < u.y.hall.s) :
    Radial.side P.top * drate D x (ray x.2) < 0 ∧
      Low 0 (u.y.hall.s * drate D x (ray x.2)) := by
  obtain ⟨s, t⟩ := q.radial ht d (show 0 ∈ heights from ⟨by norm_num, by norm_num⟩)
  rw [← q.depth_spin he] at s t
  rw [mul_left_comm] at s
  exact ⟨neg_of_mul_neg_right s hs.le, t⟩

end Quote

/-! ## Comparing the tests -/

/-- The reading at an unclipped depth. -/
structure Readoff (v z w : K) : Prop where
  pos : 0 < w
  reading : v = min 30 (max (-70) (z / w - 50))

/-- Inside the clipping limits (we keep single-sided leeway
as well). -/
abbrev colors : Set ℝ := Set.Icc (-65) 20

namespace Readoff

omit [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll] [Iron]

variable {v z w : K}

theorem capped_iff (r : Readoff v z w) {a} (ha : a ∈ colors) :
    capped v a ↔ capped (z / w) (a + 50) := by
  have lo : -(65 : K) ≤ K.real a := by
    simpa only [map_neg, map_ofNat] using K.real_strictMono.monotone ha.1
  constructor
  · intro h s hs
    have h' := h (s-50) (lt_sub_iff_add_lt.mpr hs)
    rw [map_sub, map_ofNat] at h'
    have bound := h 25 (ha.2.trans_lt (by norm_num))
    rw [map_ofNat] at bound
    ksolve [h', bound, r.reading]
  · intro h s hs
    have h' := h (s+50) (by gcongr)
    rw [map_add, map_ofNat] at h'
    ksolve [h', r.reading, lo, K.real_strictMono hs]

theorem lower (r : Readoff v z w) (hv : -60 ≤ v) : -(10*w) ≤ z := by
  ksolve [r.pos, r.reading, hv]

theorem high (r : Readoff v z w) (hz : 42*w ≤ z) : -8 ≤ v := by
  ksolve [r.pos, r.reading, hz]

theorem below (r : Readoff v z w) (h : capped v 12) : z ≤ 63*w := by
  have h' := h 13 (by norm_num)
  rw [map_ofNat] at h'
  ksolve [r.pos, r.reading, h']

theorem motion (r : Readoff v z w) {v' z' w'} (r' : Readoff v' z' w')
    {a} (ha : a ∈ colors) (h : capped v a)
    (dr : High 0 ((z'-z)/(|z|+w))) (wd : High 0 ((w'-w)/w)) :
    capped v' a :=
  (r'.capped_iff ha).mpr
    (Gauge.shift_bound r.pos r'.pos ((r.capped_iff ha).mp h) dr wd)

end Readoff

omit [Iron] in
theorem read_true_width {q} {r} (c : Current u X q r) (d) (hy : y ∈ nudge u.y.hall q) :
    Readoff (value u X d false y) (r.D d y) (r.E d y) :=
  ⟨c.pos d hy, (of_eventually_nhdsZ (c.value d false (by simp) hy) :)⟩

theorem due_high (earn : Earns u X) {q} (dq : Due u q X)
    {d} (fl : (Iron.get u X).flag d q.x) : -8 ≤ value u X d false q.x :=
  (read_true_width (earn.current dq) d (.inl rfl)).high
    (earn.flag dq (.inl rfl) fl)

namespace Quote

variable (q : Quote u P x X)
include q

theorem read (d) (hy : y ∈ nudge u.y.hall Q) :
    Readoff (value u X d false y) ((R).D d y) ((R).E d y) :=
  read_true_width q.current d hy

theorem panel (d) (hy : y ∈ nudge u.y.hall Q) :
    Readoff (value u X d (P == .wide) y) ((R).D d y) (width u P x X d y) :=
  ⟨q.width_pos d hy, (of_eventually_nhdsZ (q.current.value d _ q.wide_valid hy) :)⟩

theorem panel_value (ns : subWidth P X.role = false) (d) :
    value u X d (P == .wide) x = value u X d false x := by
  rw [(q.panel d here).reading, (q.read d here).reading, q.real_width ns]

theorem cap_old (pair : u.pair) (late : capped (value u X true false x) 12) :
    capped (value u X false false x) (-50) := by
  have v := ((q.read true here).capped_iff (a := 12) ⟨by norm_num, by norm_num⟩).mp late
  rw [(q.read false here).capped_iff (by constructor <;> norm_num), neg_add_cancel]
  exact q.narrowed (v 63 (by norm_num)) pair

theorem flagged {d} (fl : (Iron.get u X).flag d x) : -8 ≤ value u X true false x := by
  have hi : -8 ≤ value u X d false x := due_high q.earns q.due fl
  cases d with
  | true => exact hi
  | false =>
    cases p : u.pair
    · rw [(q.read true here).reading, (q.same p true).1, (q.same p true).2,
        ←(q.read false here).reading]; exact hi
    · by_contra! low
      have early := q.cap_old p (.of_le (low.le.trans (by rw [map_ofNat]; norm_num)))
      have b := early (-49) (by norm_num)
      rw [map_neg, map_ofNat] at b
      ksolve [hi, b]

theorem depth_bound (own : owns P X.role) (d) : (R).D d x ≤ 64*(R).E false x := by
  have old := (q.panel false here).below q.bound
  rw [q.real_width own.sub] at old
  ksolve [old, q.depth_both d]

theorem depth_budget (own : owns P X.role) (d) : (R).D d x ≤ gamma u.y.hall := by
  ksolve [q.depth_bound own d, q.high.width false here, q.gamma_pos]

end Quote

namespace Voice

open Quote

variable (v : Voice u μ P x X)
include v

theorem panel_motion (h : Pays u P x y X)
    {a} (ha : a ∈ colors) {d}
    (hv : capped (value u X d (P == .wide) x) a) :
    capped (value u X d (P == .wide) y) a := by
  refine (v.panel d here).motion (v.panel d h.near) ha hv ?_ ?_
  · rw [v.width_eq]
    cases e : subWidth P X.role
    · exact h.relative e d
    · exact Gauge.from_absolute v.gamma_pos (h.coarse d) (.inr v.gamma_stamp.low)
  · rw [v.width_eq]
    split
    · rw [sub_self, zero_div]; exact High.zero
    · exact h.width d

theorem motion (h : Pays u P x y X)
    (own : owns P X.role) {a} (ha : a ∈ colors) {d}
    (hv : capped (value u X d false x) a) : capped (value u X d false y) a :=
  (v.read d here).motion (v.read d h.near) ha hv (h.relative own.sub d) (h.width d)

theorem light_lower (own : owns P X.role) {d} (lo : - gamma u.y.hall ≤ (R).D d x) :
    eye u X P d x = 1 :=
  v.light own d (abs_le.mpr ⟨lo, v.depth_budget own d⟩)

theorem lit (own : owns P X.role) {d} (hv : -60 ≤ value u X d false x) :
    eye u X P d x = 1 := by
  apply v.light_lower own
  ksolve [(v.read d here).lower hv, v.high.width d here, v.gamma_pos]

theorem depth_price (own : owns P X.role) {d} (hot : 0 ≤ (R).D d x) :
    Price (gain u P) ((R).D d x) := by
  have g := Tiny.stamp_gain (v.seen.stamps false) own
  have f := (Price.ofNat 64).mul g
  rw [zero_add] at f
  exact f.of_le hot (v.depth_bound own d)

/-- Converting upper fine probes to wide ones will be possible
at exposure: the wide slot is thick enough. -/
theorem nest_width (own : owns P X.role) (hp : P = .wide) :
    Low (rate u .upper) ((R).E true x) := by
  subst P
  have s := v.seen.stamps true
  unfold stamp at s
  have n : thin X.role = false := own.thin_eq
  rw [ite_eq_right (by rw [← thin, n]; decide)] at s
  exact s.1.mono v.upper_wide

theorem dawn_width (age : u.y.slip.age = 0) (solo : u.pair = false) (hp : P.top) :
    Low (rate u P) ((R).E true x) := by
  rw [(v.same solo true).2]
  exact (v.stamp_dawn_low hp (v.seen.stamps false)).mono ((v.dawn_top age).trans (v.rate_base P))

end Voice

end

/-!
## At the address

Set-up for a packet of one or two days (`Market`).
Collect the facts we use at this packet, throughout its region;
thus we don't track all hypotheses of particular assemblies here.
In particular, keep the quotes genuine even when they point into
the *other* day. This will also help with pair/single comparisons.

Here `Address` is a point of the sweep, while `Booth` marks the smaller
region where we can demand the finer controls (and use glimpses).
-/

open ZoomCalc Room Room.Zones Room.CapStage Zinc AxK

variable [Request] [Design] [Forecast] [Block] [Zoom]
variable [Grain] [Peaks] [PiecerAll] [Iron] [Loom] [Facia] [Press]

abbrev facade (c : Coupon) (P : Panel) (d : Bool) (x : Pin) :=
  P.data (c.day d) x.1

abbrev singleEye (c : Coupon) (P : Panel) (d : Bool) (x : Pin) : Prop :=
  ∀ ⦃X Y : Token⦄, X.Valid → Y.Valid →
    0.3 ≤ eye c X P d x → 0.3 ≤ eye c Y P d x → X = Y

abbrev depth (c : Coupon) (P : Panel) (d : Bool) (x : Pin) :=
  (facade c P d x).depth x.2

abbrev retreat (c : Coupon) (P : Panel) (d : Bool) (x : Pin) :=
  (facade c P d x).retreat x.2

abbrev eyelet (c : Coupon) (P : Panel) (d : Bool) (x : Pin) :=
  (facade c P d x).eye x.2

abbrev score (c : Coupon) (P : Panel) (d : Bool) (x : Pin) :=
  (facade c P d x).score x.2

abbrev normal (c : Coupon) (P : Panel) (d : Bool) (x : Pin) :=
  (facade c P d x).normal x.2

structure Market (c : Coupon) (μ : K) : Prop extends Shelf c μ where
  rich : Rich c
  gold : Gold c
  sealed : Wallet.Sealed c
  safe (d) : Wallet.FrameSafe (c.day d)
  polish {X : Token} : X.Valid → 6 ≤ X.role.rank → Polished c μ X
  minor {X : Token} : X.Valid → X.role.rank < 6 → ∀ P d x, eye c X P d x < 0.3

  -- reading a Slot off the panel if alone, etc
  eye_pick {P d x a} : 0 < a →
    (a ≤ eyelet c P d x ↔ ∃ X : Token, X.Valid ∧ a ≤ eye c X P d x)
  awake {P d x} : -1 < depth c P d x → 0.3 ≤ eyelet c P d x
  deep {P d x} : singleEye c P d x → -1 < depth c P d x →
    ∃ X : Token, X.Valid ∧ 0.3 ≤ eye c X P d x ∧ depth c P d x ≤ (glimpse c X P d x).depth x.2
  exact_eye {P d x} {X : Token} : singleEye c P d x → X.Valid → 0.4 ≤ eye c X P d x →
    eyelet c P d x = eye c X P d x ∧ depth c P d x = (glimpse c X P d x).depth x.2 ∧
    retreat c P d x = (glimpse c X P d x).retreat x.2 ∧
    normal c P d x = (glimpse c X P d x).normal x.2

  -- use token walks for protecting sets
  alive {d v j x} : Wallet.alive (c.day d) v j x →
    ∃ X : Token, X.role.rank = j ∧ X.Valid ∧ (Iron.get c X).flag d (v, x)
  sways {d v j x y} : Wallet.sways (c.day d) v j x y →
    x = y ∨ ∃ X w, X.role.rank = j ∧ Zinc.Step c X w ∧ w.swing ∧
      w.day = d ∧ w.v = v ∧ w.run 0 = x ∧ w.run w.length = y

  -- Zinc helper calculations
  capped_cost {a j d w x} : a ∈ fees →
    (capped (cost c j d w x) a ↔
      ∀ X : Token, X.Valid → X.rank ≤ j → capped (value c X d w x) a)
  lifts_cost (j d w) : Lifts (cost c j d w)
  attains {j d w x} : cost c j d w x ∈ Set.Icc (-18) 18 →
    ∃ X : Token, X.Valid ∧ X.rank ≤ j ∧ value c X d w x = cost c j d w x
  le_cost {j d w x} {X : Token} :
    cost c j d w x ≤ 18 → X.Valid → X.rank ≤ j →
      value c X d w x ≤ cost c j d w x
  slope {X q w d} : Due c q X → (w = true → q.high ∧ Top c.y.hall q) →
    value c X d w q.x ∈ Set.Icc (-57) 18 →
    HolAt (value c X d w) q.x ∧
    ∀ τ : KV 4, ∃ α ∈ heights,
      difZ (value c X d w) q.x (0, τ) =
        (reply c X q).slope d α q.x τ / (reply c X q).cost c.y.hall d w q.x

/-- Licensed sweep. -/
structure Register (c : Coupon) (μ : K) (P : Panel) : Prop extends Market c μ where
  license : Licensed c μ P

structure Address (c : Coupon) (μ : K) (P : Panel) (x : Pin) : Prop
    extends Register c μ P where
  place : x ∈ zone c.y P 12

structure Booth (c : Coupon) (μ : K) (P : Panel) (x : Pin) : Prop
    extends Address c μ P x where
  paid : belt 0.385 x.2
  hood : P = .lower → hood p 0.60 x.2

variable {c : Coupon} {μ : K} {P : Panel} {x y : Pin} {a t : ℝ} {X Y : Token}
variable {i : Seal} {d : Bool}
local notation "Q" => query P x

section
omit [Block] [Grain] [Peaks] [PiecerAll] [Iron] [Facia] [Press]

theorem zone_mono {b} {a₁ a₂} (ha : a₁ ≤ a₂) :
    zone b P a₁ ⊆ zone b P a₂ :=
  fun _ h => capped.mono h ha

omit [Loom] [Zoom] [Request] [Design] [Forecast]

theorem fee12 : (12 : ℝ) ∈ fees := ⟨by norm_num, by norm_num⟩

theorem fees_color (ha : a ∈ fees) : a ∈ colors :=
  ⟨le_trans (by norm_num) ha.1, ha.2.trans (by norm_num)⟩

theorem levels_fee (ha : a ∈ levels) : a ∈ fees :=
  ⟨le_trans (by norm_num) ha.1, ha.2.trans (by norm_num)⟩

theorem levels_le (ha : a ∈ levels) : a ≤ 12 :=
  ha.2.trans (by norm_num)

theorem topLevel : (10 : ℝ) ∈ levels :=
  ⟨by norm_num, le_rfl⟩

theorem top_iff : P.top ↔ P ≠ .lower := by cases P <;> decide

end

namespace Register

variable (r : Register c μ P)
include r

theorem address (ha : a ∈ levels) (hx : x ∈ zone c.y P a) : Address c μ P x :=
  ⟨r, zone_mono (levels_le ha) hx⟩

theorem booth (ha : a ∈ levels) (hx : x ∈ (c.face μ P).pocket a) :
    Booth c μ P x :=
  ⟨r.address ha hx.1, belt_mono hx.2.1 (by norm_num), hx.2.2⟩

end Register

/-- What the markings have to read (always the width for the sweep). -/
def Marks (c : Coupon) (P : Panel) (d : Bool) (x : Pin) (a : ℝ) : Prop :=
  ∀ X : Token, X.Valid → capped (value c X d (P == .wide) x) a

namespace Market

variable (m : Market c μ)
include m

theorem marks_iff (ha : a ∈ fees) :
    capped (cost c 9 d (P == .wide) x) a ↔ Marks c P d x a := by
  rw [m.capped_cost ha]
  exact ⟨fun h X hx => h X hx X.rank_mem.2, fun h X hx _ => h X hx⟩

theorem read_zone (ha : a ∈ fees) (d) :
    x ∈ zone (c.day d) P a ↔
      far c.y.hall x.2 ∧ side c.y.hall P x.2 ∧ Marks c P d x a := by
  rw [m.gold.zone _ _ _ ha, m.marks_iff ha]

theorem harbor (v) : Wallet.Harbor c v (Wallet.cap 0.385 0.60) :=
  m.sealed.cap v ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

theorem strong {x} (he : 0.3 ≤ eye c X P d x) (hx : X.Valid) : 6 ≤ X.role.rank :=
  le_of_not_gt (fun lt => he.not_gt (m.minor hx lt _ _ _))

theorem eye_guarded (hx : X.Valid) {x} (he : 0.3 ≤ eye c X P d x) : Guarded c P x.2 := by
  obtain ⟨b, l⟩ := (m.polish hx (m.strong he hx)).lid.eye _ _ _ he
  exact ⟨capped.of_le (b.trans (by rw [real_decimal]; norm_num)), l⟩

end Market

namespace Address

variable (A : Address c μ P x)
include A

theorem safe_place :
    far c.y.hall x.2 ∧ side c.y.hall P x.2 ∧
      capped (cost c 9 false (P == .wide) x) 12 :=
  (A.gold.zone false P x fee12).mp A.place

theorem marks : Marks c P false x 12 :=
  (A.marks_iff fee12).mp A.safe_place.2.2

theorem clear : sideClear c.y.hall P x.2 :=
  A.gold.clear (d := false) fee12 A.place

theorem head : Top c.y.hall Q ↔ P.top :=
  ⟨fun h => (A.align A.safe_place.2.1 A.clear).mp h.2,
    fun hp => ⟨rfl, (A.align A.safe_place.2.1 A.clear).mpr hp⟩⟩

theorem anchor (polar : P = .lower → Zinc.polar x.2) : Anchor c Q := by
  refine A.gold.anchor (q := Q) ?_ (A.safe_place.2.2.mono (by norm_num))
  constructor
  · exact ⟨by change (3 : ℤ) ≤ 9; decide, le_rfl⟩
  · exact Or.inl A.safe_place.1
  · intro _
    by_cases hp : P = .lower
    · exact Or.inr ⟨show (8 : ℤ) ≤ 9 by decide, polar hp⟩
    · exact Or.inl (A.head.mpr (top_iff.mpr hp))
  · intro w
    exact ⟨rfl, A.head.mpr ((beq_iff_eq.mp w : P = .wide) ▸ rfl)⟩

theorem quote (g : Due c Q X) : Quote c P x X :=
  ⟨g, A.rich.slot g.valid, A.head, A.marks _ g.valid⟩

theorem cross (g : Due c Q X) (h : Due c Q Y) (ne : X ≠ Y) :
    Cross c.y.hall Q X Y (panelReply c P x X) (panelReply c P x Y) :=
  (A.rich.pair g.valid h.valid ne).cross g h

theorem guarded (g : Guarded c P x.2) : Booth c μ P x :=
  ⟨A, belt_mono g.belt (by norm_num), g.pouch.2⟩

end Address

section
omit [Press] [Facia] [Loom]

theorem due_eye (anc : Anchor c Q) (hx : X.Valid)
    (hy : y ∈ nudge c.y.hall Q) (he : 0.3 ≤ eye c X P d y) : Due c Q X :=
  ⟨hx, X.rank_mem.2, anc, y, hy, d, Or.inr (Or.inl ⟨rfl, P, he⟩)⟩

theorem due_value (anc : Anchor c Q) (hx : X.Valid)
    (hy : y ∈ nudge c.y.hall Q) (hv : -60 ≤ value c X d false y) : Due c Q X :=
  ⟨hx, X.rank_mem.2, anc, y, hy, d, Or.inl ⟨false, by simp, (by norm_num : (-69 : K) ≤ -60).trans hv⟩⟩

theorem due_panel (anc : Anchor c Q) (hx : X.Valid)
    (hy : y ∈ nudge c.y.hall Q) (hv : -60 ≤ value c X d (P == .wide) y) : Due c Q X :=
  ⟨hx, X.rank_mem.2, anc, y, hy, d,
    Or.inl ⟨_, anc.wide, (by norm_num : (-69 : K) ≤ -60).trans hv⟩⟩

theorem due_flag (anc : Anchor c Q) (hx : X.Valid) (fl : (Iron.get c X).flag d x) : Due c Q X :=
  ⟨hx, X.rank_mem.2, anc, x, Or.inl rfl, d, Or.inr (Or.inr fl)⟩

end

namespace Booth

variable (B : Booth c μ P x)
include B

theorem shell : shell x.2 := belt_shell B.paid

theorem round : ExactPrice 0 (srad x.2) := B.shell.round

theorem anchored : Anchor c Q :=
  B.anchor fun hp => B.polar B.shell (hood_mono (B.hood hp) (by norm_num) (by norm_num))

end Booth

/-- Paid address with a seal. Keeps track, in particular,
of roost eligibility. -/
structure Post (c : Coupon) (μ : K) (P : Panel) (x : Pin) (i : Seal) : Prop
    extends Booth c μ P x where
  badge : Badge i P
  claim : i.earned c μ
  roost : i = .roost → x.2 ∈ Panel.crown c.y.hall

theorem Booth.std (B : Booth c μ P x) : Post c μ P x (standard P) :=
  ⟨B, standard_badge _, B.license.standard_claim, fun e => ((standard_base _) e).elim⟩

namespace Post

variable (T : Post c μ P x i)
include T

theorem charge : i.charge c x := by
  cases T.badge
  · exact ⟨T.paid, T.anchored, T.head.mpr rfl⟩
  · exact ⟨T.paid, T.anchored, T.head.mpr rfl, T.roost rfl⟩
  · exact ⟨T.paid, T.anchored, T.head.mpr rfl⟩
  · exact ⟨T.paid, T.anchored, mt T.head.mp (by decide), T.hood rfl⟩

theorem gleam (g : Due c Q X) : Gleam i c μ X P x (panelReply c P x X) := by
  have w := (T.polish g.valid (T.quote g).rank).gleam i T.claim P T.badge.same x T.charge
  rw [T.badge.query_eq x] at w
  exact w g

end Post

theorem Booth.voice (B : Booth c μ P x) (g : Due c Q X) : Voice c μ P x X :=
  ⟨B.toTiny, B.quote g, B.gamma_gap, B.std.gleam g⟩

/-! ## Using glimpses

On suitable paths through paid regions one can sum the exposures
without softening them. Here we show that the panel actually captures
at most one slot when it counts.
-/

open Quote (here Relative)

theorem Address.unique (A : Address c μ P x) (g : Due c Q X) (h : Due c Q Y)
    (x's : owns P X.role) (y's : owns P Y.role) : X = Y := by
  by_contra ne
  exact (A.cross g h ne).distinct rfl ((A.quote g).owner.mpr x's) ((A.quote h).owner.mpr y's)

structure Mirrors (c : Coupon) (P : Panel) (x : Pin) (d : Bool) (X : Token) (y : Pin) : Prop where
  depth : depth c P d y = (panelReply c P x X).D d y
  retreat : retreat c P d y = (panelReply c P x X).E d y
  normal : normal c P d y = (glimpse c X P d y).normal y.2

local notation "R" => panelReply c P x X

namespace Post

variable (T : Post c μ P x i)
include T
variable (n : y ∈ nudge c.y.hall (query P x)) (k : (i.grid c μ).near x y)
include n k

theorem owner (hx : X.Valid) (he : 0.3 ≤ eye c X P d y) : owns P X.role := by
  have g := due_eye T.anchored hx n he
  exact (T.quote g).owner.mp ((T.gleam g).depth d y k he).1

theorem single : singleEye c P d y :=
  fun _ _ hx hy ex ey =>
    T.unique (due_eye T.anchored hx n ex) (due_eye T.anchored hy n ey)
      (T.owner n k hx ex) (T.owner n k hy ey)

theorem mirrors (hx : X.Valid) (he : 0.4 ≤ eye c X P d y) :
    Mirrors c P x d X y := by
  have he' := (show (0.3 : K) ≤ 0.4 by norm_num).trans he
  obtain ⟨_, D, E⟩ := (T.gleam (due_eye T.anchored hx n he')).depth d y k he'
  obtain ⟨_, D', E', N⟩ := T.exact_eye (T.single n k) hx he
  exact ⟨D'.trans D, E'.trans E, N⟩

end Post

/-- A glimpse crossing the threshold of panel exposure. -/
structure Focus (c : Coupon) (P : Panel) (d : Bool) (x : Pin) (X : Token) : Prop where
  valid : X.Valid
  open_eye : ¬capped (eye c X P d x) 0.6

omit [Block] [Grain] [Peaks] [Iron] [Loom] [Facia] [Press] in
theorem Focus.seen (f : Focus c P d x X) : 0.4 ≤ eye c X P d x := by
  by_contra! v
  exact f.open_eye (.of_le (v.le.trans (by rw [real_decimal]; norm_num)))

abbrev exposed (c : Coupon) (P : Panel) (d : Bool) (x : Pin) : Prop :=
  ¬capped (eyelet c P d x) 0.6

theorem Market.exposure (m : Market c μ) :
    exposed c P d x ↔ ∃ X, Focus c P d x X := by
  constructor
  · intro h
    have l : 0 < eyelet c P d x := by
      by_contra! h'
      exact h (.of_le (h'.trans (by rw [real_decimal]; norm_num)))
    obtain ⟨X, hx, he⟩ := (m.eye_pick l).mp (le_refl (eyelet c P d x))
    exact ⟨X, hx, fun cap => h (cap.of_smaller he)⟩
  · rintro ⟨X, f⟩ cap
    exact f.open_eye (cap.of_smaller
      ((m.eye_pick (lt_of_lt_of_le (by norm_num) f.seen)).mpr ⟨X, f.valid, le_rfl⟩))

/-- Address capturing a slot. -/
structure Capture (c : Coupon) (μ : K) (P : Panel) (d : Bool) (x : Pin) (X : Token)
    : Prop extends Booth c μ P x, Focus c P d x X

theorem Address.capture (A : Address c μ P x) (ex : exposed c P d x) :
    ∃ X, Capture c μ P d x X := by
  obtain ⟨X, f⟩ := A.exposure.mp ex
  exact ⟨X, A.guarded (A.eye_guarded f.valid (le_trans (by norm_num) f.seen)), f⟩

namespace Capture

variable (f : Capture c μ P d x X)
include f

theorem exposed : exposed c P d x := f.exposure.mpr ⟨X, f.toFocus⟩

theorem eye30 : 0.3 ≤ eye c X P d x := le_trans (by norm_num) f.seen

theorem guard : Guarded c P x.2 := f.eye_guarded f.valid f.eye30

theorem usable : Slope c P x :=
  f.guard.slope f.toShelf f.safe_place.2.1

theorem due : Due c Q X :=
  due_eye f.anchored f.valid here f.eye30

theorem live : Voice c μ P x X :=
  f.voice f.due

theorem same : Mirrors c P x d X x :=
  f.std.mirrors here ((grid_equivalence _ _ _).refl _) f.valid f.seen

theorem own : owns P X.role :=
  f.std.owner here ((grid_equivalence _ _ _).refl _) f.valid f.eye30

theorem tag : (R).tag = some P :=
  f.live.owner.mpr f.own

end Capture

/-! ## Temperature

Read temperature off the owner's slot value. It is important to
prove this even before we know a paid address: a warm marking
itself must have put us inside.
-/

abbrev mild : Set ℝ := Set.Icc 0 1

def Cold (c : Coupon) (P : Panel) (d : Bool) (x : Pin) (t : ℝ) : Prop :=
  ∀ X : Token, X.Valid → owns P X.role → capped (value c X d false x) (t-50)

section
omit [Request] [Design] [Forecast] [Block] [Grain] [Peaks] [PiecerAll] [Iron] [Loom] [Facia] [Press]

omit [Zoom] in
theorem mild_color (ht : t ∈ mild) : t-50 ∈ colors :=
  ⟨by linarith only [ht.1], by linarith only [ht.2]⟩

theorem cold60 (ht : t ∈ mild) {v : K} (hv : v ≤ -60) : capped v (t-50) := by
  refine capped.of_le (hv.trans ?_)
  rw [← map_ofNat K.real 60, ← map_neg]
  exact K.real_strictMono.monotone (by linarith only [ht.1])

end

theorem Market.retreat_pos (m : Market c μ) (P d x) :
    0 < retreat c P d x := (m.safe d).retreat _ _ _

theorem Market.score_eq (m : Market c μ) (P d x) :
    score c P d x = depth c P d x / retreat c P d x := (m.safe d).score _ _ _

theorem Capture.cap (f : Capture c μ P d x X) (ht : t ∈ mild) :
    capped (value c X d false x) (t-50) ↔ capped (score c P d x) t := by
  rw [(f.live.read d here).capped_iff (mild_color ht), sub_add_cancel,
    f.score_eq, f.same.depth, f.same.retreat]

theorem Booth.capture_light (B : Booth c μ P x) (hx : X.Valid)
    (he : eye c X P d x = 1) : Capture c μ P d x X := by
  refine ⟨B, hx, ?_⟩
  rw [he, ← map_one K.real, capped.real_iff]
  norm_num

namespace Address

variable (A : Address c μ P x)
include A

theorem from_depth (hd : -gamma c.y.hall ≤ depth c P d x) :
    ∃ X, Capture c μ P d x X := by
  have h : -1 < depth c P d x := by
    unfold gamma at hd
    ksolve [hd, A.power (q := 272) (by decide), A.small]
  obtain ⟨Y, vY, eY⟩ := (A.eye_pick (a := 0.3) (by norm_num)).mp (A.awake h)
  have B := A.guarded (A.eye_guarded vY eY)
  have k := (grid_equivalence (standard P) c μ).refl x
  obtain ⟨X, vX, eX, le⟩ := A.deep (B.std.single here k) h
  have g := due_eye B.anchored vX here eX
  rw [((B.std.gleam g).depth _ _ k eX).2.1] at le
  exact ⟨X, B.capture_light vX
    ((B.voice g).light_lower (B.std.owner here k vX eX) (hd.trans le))⟩

theorem warm_depth (ht : t ∈ mild) (w : ¬capped (score c P d x) t) :
    0 < depth c P d x := by
  by_contra! n
  refine w (.of_le ?_)
  rw [A.score_eq]
  exact (div_nonpos_of_nonpos_of_nonneg n (A.retreat_pos _ _ _).le).trans
    (by rw [← map_zero K.real]; exact K.real_strictMono.monotone ht.1)

theorem warm (ht : t ∈ mild) (w : ¬capped (score c P d x) t) :
    ∃ X, Capture c μ P d x X :=
  A.from_depth ((neg_nonpos.mpr A.gamma_stamp.pos.le).trans (A.warm_depth ht w).le)

theorem high_owner (hx : X.Valid) (own : owns P X.role)
    (hv : -60 ≤ value c X d false x) :
    Capture c μ P d x X := by
  have seat := A.rich.located hx d false x (.inl hv)
  have b := belt_mono (A.belt_located seat) (b := 0.385) (by norm_num)
  have sh := belt_shell b
  have pole (hp : P = .lower) : X.role = .pole := (hp ▸ own : owns .lower _)
  have anch : Anchor c Q := A.anchor fun hp =>
    A.polar sh ((A.polish hx own.rank).lid.pole (pole hp) _ _ hv)
  have g := due_value anch hx here hv
  have B : Booth c μ P x := by
    refine ⟨A, b, fun hp => (A.hood_iff sh (by norm_num)).mpr (.of_le ?_)⟩
    exact ((A.quote g).high.polar_pole (pole hp)).trans (by rw [real_decimal];norm_num)
  exact B.capture_light hx ((B.voice g).lit own hv)

theorem cold (ht : t ∈ mild) :
    Cold c P d x t ↔ capped (score c P d x) t := by
  constructor
  · intro cold
    by_contra w
    obtain ⟨X, f⟩ := A.warm ht w
    exact w ((f.cap ht).mp (cold X f.valid f.own))
  · intro hc X hx own
    rcases le_total (value c X d false x) (-60) with h|h
    · exact cold60 ht h
    · exact ((A.high_owner hx own h).cap ht).mpr hc

theorem flagged (hx : X.Valid) (own : owns P X.role) (fl : (Iron.get c X).flag d x) :
    -8 ≤ value c X true false x := by
  have today : Due c Q X := by
    by_cases hp : P = .lower
    · -- Here the low query doesn't yet require polar location.
      subst P
      have dom : Domain c (qlow 9 x) :=
        ⟨⟨show (3 : ℤ) ≤ 9 by decide, le_rfl⟩, Or.inl A.safe_place.1, by simp [qlow], by simp [qlow]⟩
      have anc := A.gold.anchor dom (A.safe_place.2.2.mono (by norm_num))
      have g : Due c (qlow 9 x) X :=
        ⟨hx, X.rank_mem.2, anc, x, Or.inl rfl, d, Or.inr (Or.inr fl)⟩
      have hv : -8 ≤ value c X d false x := due_high (A.rich.slot hx) g fl
      exact (A.high_owner hx own (le_trans (by norm_num) hv)).due
    · exact due_flag (A.anchor (fun he => (hp he).elim)) hx fl
  exact (A.quote today).flagged fl

theorem expires (hx : X.Valid) (own : owns P X.role)
    (ht : t ∈ mild) (hc : capped (score c P true x) t) :
    ¬ (Iron.get c X).flag d x := by
  intro fl
  have lo := A.flagged hx own fl
  have hi := (A.cold ht).mpr hc X hx own (-40) (by linarith only [ht.2])
  rw [map_neg, map_ofNat] at hi
  ksolve [lo, hi]

end Address

/-! ## Motion, relative payments -/

/-- Relative depth condition at exposure (condition after
the grid-motion part of a probe). -/
def Linked (c : Coupon) (P : Panel) (d : Bool) (x y : Pin) : Prop :=
  exposed c P d x →
    High 0 ((depth c P d y - depth c P d x) / (|depth c P d x| + retreat c P d x))

/-- For moving within a paid sweep. -/
structure Payment (c : Coupon) (μ : K) (P : Panel) (x y : Pin) : Prop
    extends Booth c μ P x where
  delta : Drift c x y
  paid_slot {X : Token} : Due c (query P x) X → Pays c P x y X

variable [AxK.Theory] [ArcTheory] [GenericAPI.SizeTheory]

namespace Payment

variable (w : Payment c μ P x y)
include w
omit [ArcTheory]

theorem nudge : y ∈ nudge c.y.hall Q := w.delta.nudge w.toTiny w.round P

theorem zone (ha : a ∈ fees) (hx : x ∈ zone c.y P a) : y ∈ Zinc.zone c.y P a := by
  obtain ⟨-, -, marks⟩ := (w.read_zone ha false).mp hx
  have b := w.delta.keep_belt w.toTiny w.paid
  have s := w.keep_side w.shell (belt_shell b) w.delta w.clear
  refine (w.read_zone ha false).mpr ⟨?_, s, ?_⟩
  · by_cases hp : P = .lower
    · exact ((w.harbor y.1).high ⟨b, w.delta.keep_hood w.toTiny (w.hood hp)⟩).le
    · exact w.toShelf.far (le_trans (by norm_num) (w.above s (top_iff.mpr hp)))
  · intro X hv
    rcases le_total (-60) (value c X false (P == .wide) y) with hi|lo
    · have g := due_panel w.anchored hv w.nudge hi
      exact (w.voice g).panel_motion (w.paid_slot g) (fees_color ha) (marks _ hv)
    · refine capped.of_le (lo.trans ?_)
      rw [← map_ofNat K.real 60, ← map_neg]
      exact K.real_strictMono.monotone (le_trans (by norm_num) ha.1)

theorem destination : Address c μ P y := ⟨w.toRegister, w.zone fee12 w.place⟩

theorem pocket (ha : a ∈ levels) (hx : x ∈ (c.face μ P).pocket a) :
    y ∈ (c.face μ P).pocket a :=
  ⟨w.zone (levels_fee ha) hx.1, w.delta.keep_pouch w.toTiny hx.2⟩

omit [AxK.Theory] [GenericAPI.SizeTheory] in
theorem roost (hx : x ∈ (c.face μ P).roost) : y ∈ (c.face μ P).roost :=
  ⟨hx.1, hx.2.1, w.delta.keep_crown w.toTiny hx.2.2⟩

theorem keep_cold (ht : t ∈ mild) (hc : capped (score c P d x) t) : capped (score c P d y) t := by
  refine (w.destination.cold ht).mp (fun X hv own => ?_)
  rcases le_total (-60) (value c X d false y) with hi|lo
  · have g := due_value w.anchored hv w.nudge hi
    exact (w.voice g).motion (w.paid_slot g) own (mild_color ht)
      ((w.cold ht).mpr hc X hv own)
  · exact cold60 ht lo

end Payment

omit [ArcTheory] in
theorem Address.glow_payment (A : Address c μ P x)
    (hp : P.top) (age : c.y.slip.age = 0) (solo : c.pair = false)
    (gl : Glow c x y) : Payment c μ P x y :=
  let B : Booth c μ P x := ⟨A, gl.belt, fun e => ((top_iff.mp hp) e).elim⟩
  ⟨B, gl.toDrift, fun g =>
    (B.voice g).dawn hp age solo (gl.nudge A.toTiny B.round _) gl.time gl.high gl.stride⟩

namespace Post

variable (T : Post c μ P x i) (k : (i.grid c μ).near x y)
include T k

omit [GenericAPI.SizeTheory] in
theorem step : Drift c x y := T.drift T.badge T.round.low k

theorem nudge : y ∈ nudge c.y.hall Q := (T.step k).nudge T.toTiny T.round _

theorem focus : Focus c P d x X ↔ Focus c P d y X := by
  constructor
  · intro f
    have g := due_eye T.anchored f.valid here (le_trans (by norm_num : (0.3 : K) ≤ 0.4) f.seen)
    have diff := ((T.gleam g).ride d y k).2.2
    exact ⟨f.valid, mt (capped_high_iff diff).mpr f.open_eye⟩
  · intro f
    have g := due_eye T.anchored f.valid (T.nudge k)
      (le_trans (by norm_num : (0.3 : K) ≤ 0.4) f.seen)
    have diff := ((T.gleam g).ride d y k).2.2
    exact ⟨f.valid, mt (capped_high_iff diff).mp f.open_eye⟩

theorem exposures : exposed c P d x ↔ exposed c P d y := by
  rw [T.exposure, T.exposure]
  exact exists_congr fun _ => T.focus k

theorem next (f : Capture c μ P d x X) : Mirrors c P x d X y :=
  T.mirrors (T.nudge k) k f.valid ((T.focus k).mp f.toFocus).seen

theorem linked : Linked c P d x y ↔
    ∀ X : Token, Capture c μ P d x X → Relative (panelReply c P x X) d x y := by
  constructor
  · intro h X f
    have l := h f.exposed
    rwa [f.same.depth, f.same.retreat, (T.next k f).depth] at l
  · intro h ex
    obtain ⟨X, f⟩ := T.capture ex
    rw [f.same.depth, f.same.retreat, (T.next k f).depth]
    exact h X f

theorem payment (l : Linked c P true x y) : Payment c μ P x y :=
  ⟨T.toBooth, T.step k, fun g =>
    (T.voice g).pays T.badge (T.gleam g) (T.nudge k) k
      fun _ light => (T.linked k).mp l _ (T.capture_light g.valid light)⟩

theorem old_link (l : Linked c P true x y) : Linked c P false x y :=
  (T.linked k).mpr fun _ f => ((T.payment k l).paid_slot f.due).relative f.own.sub false

omit k in
theorem fine (hi : High (gridFine c) (y-x)) :
    (i.grid c μ).near x y ∧ Linked c P true x y :=
  let k' := T.fine_grid T.badge T.round.low hi
  ⟨k', (T.linked k').mpr fun _ f => f.live.fine T.round hi f.own⟩

end Post

theorem Booth.to_wide (B : Booth c μ .wide x)
    (f : Grip c.y.hall.s (rate c .upper) x y) : (c.face μ .wide).near x y := by
  have le : rate c .wide ≤ rate c .upper := B.rate_base _
  have k : ((standard .wide).grid c μ).near x y := near_base.mpr (f.mono le)
  refine ⟨standard_pace.mp k, (B.std.linked (d := true) k).mpr ?_⟩
  exact fun _ g => g.live.finer le B.round f g.own (g.live.nest_width g.own rfl)

theorem Booth.at_dawn (B : Booth c μ P x) (age : c.y.slip.age = 0)
    (solo : c.pair = false) (hp : P.top) (k : (c.face μ P).frame.pace x y) :
    (c.face μ P).near x y := by
  have k' := standard_pace.mpr k
  exact ⟨k, (B.std.linked (d := true) k').mpr fun _ g =>
    g.live.finer le_rfl B.round (near_base.mp k') g.own (g.live.dawn_width age solo hp)⟩

/-! ## Patch and derivatives at exposure

Grid-stable re-reading implies the Facet depth agrees locally
with the unclipped depth. Thus we can differentiate. In fact,
we obtain holomorphicity through the whole patch.
-/

namespace Post

variable (T : Post c μ P x i)
include T

theorem patch (ex : exposed c P true x) :
    (c.face μ P).Patch x {y | (i.grid c μ).near x y} (i.grid c μ).T := by
  obtain ⟨X, f⟩ := T.capture ex
  have g := T.gleam f.due
  obtain ⟨hd, he⟩ := g.patch f.tag true
  constructor
  · exact hd.congr fun _ k => (T.next k f).depth.symm
  · exact he.congr fun _ k => (T.next k f).retreat.symm
  · intro y k
    change High _ (depth c P true y - depth c P true x)
    rw [f.same.depth, (T.next k f).depth]
    have hi := (g.ride true y k).1
    rwa [T.badge.cost, f.own.sub, ite_eq_right (by decide)] at hi
  · intro y k
    change High 0 ((retreat c P true y - retreat c P true x) / retreat c P true x)
    rw [f.same.retreat, (T.next k f).retreat]
    exact (g.ride true y k).2.1

end Post

namespace Capture

variable (f : Capture c μ P d x X)
include f

theorem local_depth :
    depth c P d =ᶠ[nhdsZ x] (R).D d :=
  Filter.eventually_of_mem (f.grid_neighborhood (standard_badge P) f.round.low)
    (fun _ k => (f.std.next k f).depth)

theorem hol : HolAt (depth c P d) x :=
  (f.live.depth_hol d).congr f.local_depth.symm

theorem dif (v : KV 4) :
    difZ (depth c P d) x (0, v) = (R).slope d 0 x v :=
  ((f.live.depth_has d v).congr f.local_depth.symm).difZ

theorem radial_derivative :
    let w := bearing P * difZ (depth c P d) x (0, radial c x)
    w < 0 ∧ Low 0 w := by
  rw [f.dif]
  obtain ⟨s, l⟩ := f.live.radial f.usable.lower d (a := 0) ⟨by norm_num, by norm_num⟩
  refine ⟨s, ?_⟩
  rw [bearing_eq]
  split
  · rw [neg_one_mul]; exact l.neg
  · rw [one_mul]; exact l

omit [AxK.Theory] [ArcTheory] [GenericAPI.SizeTheory] in
theorem price (w : 0 ≤ depth c P d x) : Price (gain c P) (depth c P d x) := by
  rw [f.same.depth] at *
  exact f.live.depth_price f.own w

end Capture

omit [AxK.Theory] [ArcTheory] [GenericAPI.SizeTheory] in
theorem Booth.upgrade (B : Booth c μ .wide x) (h : x ∈ (c.face μ .wide).roost) :
    Post c μ .wide x .roost :=
  ⟨B, .roost, ⟨B.std.claim, h.2.1⟩, fun _ => h.2.2⟩

namespace Capture

variable (f : Capture c μ P true x X)
include f

local notation "F" => c.face μ P

theorem depth_face : (F).Depth x := by
  obtain ⟨s, l⟩ := f.live.depth_radial f.usable.lower f.local_depth f.spin_pos
  refine ⟨f.retreat_pos P true x, f.score_eq P true x, l, s, ?_, ?_⟩
  · have patch := f.std.patch f.exposed
    rw [standard_T] at patch
    exact (show {y | ((standard P).grid c μ).near x y} = {y | (F).frame.pace x y} from
      Set.ext fun _ => standard_pace) ▸ patch
  · intro h
    have pw := h.1
    subst P
    exact (f.upgrade h).patch f.exposed

theorem normal_face (j) :
    (F).normal x j = (F).d x (Pi.single j 1) / (F).d x (ray x.2) ∧
    |(F).normal x j - ray x.2 j| ≤ 1e-18 := by
  have rate (v) : (F).d x v = drate ((R).D true) x v :=
    (f.live.depth_drate f.local_depth v).trans
      (f.live.depth_drate Filter.EventuallyEq.rfl v).symm
  rw [rate, rate, show (F).normal x = _ from f.same.normal,
    show (1e-18 : K) = 1/10^18 by norm_num]
  exact f.live.seen.normal true f.eye30 j

end Capture

/-! ## Comparing packets -/

local notation "F" => c.face μ P

theorem Booth.pays_fee (B : Booth c μ P x) (m : (F).near x y) :
    Payment c μ P x y :=
  B.std.payment (standard_pace.mpr m.1) m.2

namespace Register

variable (r : Register c μ P)
include r

section
omit [AxK.Theory] [ArcTheory] [GenericAPI.SizeTheory]

theorem lifts_score (d) : Lifts (score c P d) :=
  (r.safe d).lifts.score P

theorem lifts_depth (d) : Lifts (depth c P d) :=
  (r.safe d).lifts.depth P

theorem lifts_normal (d) : Lifts (normal c P d) :=
  (r.safe d).lifts.normal P

theorem stable (ha : a ∈ fees) (hx : x ∈ (F).zone a) : disc (F).width x ⊆ (F).zone a := by
  have le : c.y.slip.x * SmoothBranching.ADS.c 99 ≤ (F).width :=
    mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((Slot.lt_step _).le.trans
        (c_step (by decide) (by decide +kernel) (by decide +kernel))))
      c.y.slip.pos.le
  intro y (hy : High (F).width (y-x))
  have test := (r.safe false).width.panel (x := x) (y := y) (.inl (hy.price.mono le)) P
  exact (test.cap ha).mp hx

theorem rate_from : rate (c.single false) P ≤ rate c P := by
  cases P
  · exact le_rfl
  · exact r.reckoned.stepB
  · exact le_rfl

theorem rate_to : rate c P ≤ rate (c.single true) P := by
  cases P
  · exact le_rfl
  · exact le_rfl
  · exact r.reckoned.stepC

theorem advance (pair : c.pair) (ha : a ∈ fees) :
    zone c.z P a ⊆ zone c.y P a :=
  (r.gold.advance_zone P pair ha).trans (zone_mono (by split; rfl; exact ha.1))

theorem out_of_pair (pair : c.pair) :
    Coupon.Follows F ((c.single true).face μ P) := by
  let g := (c.single true).face μ P
  have pace {x y} (m : g.frame.pace x y) : (F).frame.pace x y := by
    rw [Grip.pace_iff] at *
    change Grip c.z.hall.s (rate (c.single true) P) _ _ at m
    rw [r.hall] at m
    exact m.mono r.rate_to
  have z {a} (ha : a ∈ levels) : g.zone a ⊆ (F).zone a := r.advance pair (levels_fee ha)
  have p {a} (ha : a ∈ levels) : g.pocket a ⊆ (F).pocket a :=
    fun _ h => ⟨z ha h.1, h.2⟩
  refine ⟨fun _ => z, fun _ => p, fun _ ha _ h => ⟨z ha h.1, h.2⟩, ?_, r.rate_to⟩
  exact fun _ ha _ h => ⟨h.1, p ha h.2.1, fun q hq =>
    ⟨pace (h.2.2 q hq).1, (h.2.2 q hq).2⟩⟩

end

end Register

omit [AxK.Theory] [ArcTheory] [GenericAPI.SizeTheory] in
theorem Address.stale (A : Address c μ P x) (pair : c.pair)
    (late : ∀ X, Due c Q X → owns P X.role → capped (value c X true false x) 12)
    (ht : t ∈ mild) : capped (score c P false x) t := by
  apply (A.cold ht).mp
  intro X hx own
  rcases le_total (-60) (value c X false false x) with hi|lo
  · have f := A.high_owner hx own hi
    exact (f.live.cap_old pair (late _ f.due own)).mono (by linarith only [ht.1])
  · exact cold60 ht lo

namespace Register

variable (r : Register c μ P)
include r

omit [AxK.Theory] [ArcTheory] [GenericAPI.SizeTheory] in
theorem passes (pair : c.pair) (ha : a ∈ levels) (ht : t ∈ mild) :
    zone c.z P a ⊆ ((c.single false).face μ P).cold a t := by
  intro x hx
  have z := r.advance pair (levels_fee ha) hx
  have A := r.address ha z
  have marks := ((r.read_zone (levels_fee ha) true).mp hx).2.2
  refine ⟨z, A.stale pair (fun X g own => ?_) ht⟩
  rw [←(A.quote g).panel_value own.sub]
  exact (marks X g.valid).mono (levels_le ha)

theorem into_pair (pair : c.pair) :
    Coupon.Follows ((c.single false).face μ P) F := by
  refine ⟨fun _ _ _ h => h, fun _ _ _ h => h, ?_, ?_, r.rate_from⟩
  · intro a ha x hx
    have A := r.address ha hx.1
    have l : (0.2 : ℝ) ∈ mild := ⟨by norm_num, by norm_num⟩
    have cold : Cold c P true x 0.2 := (A.cold l).mpr hx.2
    exact ⟨hx.1, A.stale pair (fun X g own => (cold X g.valid own).mono (by norm_num)) l⟩
  · intro a ha b hb
    have T := (r.booth ha hb.2.1).std
    refine ⟨hb.1, hb.2.1, fun v hv => ?_⟩
    have k := hb.2.2 v hv
    refine ⟨?_, T.old_link (standard_pace.mpr k.1) k.2⟩
    exact (Grip.pace_iff _).mpr (((Grip.pace_iff _).mp k.1).mono r.rate_from)

end Register

namespace Register

variable (r : Register c μ .upper)
include r

section
omit [AxK.Theory] [ArcTheory] [GenericAPI.SizeTheory]

theorem wide : Register c μ .wide := ⟨r.toMarket, r.license⟩

theorem nest (ha : a ∈ levels) :
    (c.face μ .upper).zone a ⊆ (c.face μ .wide).zone a :=
  r.gold.nest false (levels_fee ha)

theorem nest_pocket (ha : a ∈ levels) :
    (c.face μ .upper).pocket a ⊆ (c.face μ .wide).pocket a :=
  fun _ h => ⟨r.nest ha h.1, h.2.1, by intro; contradiction⟩

end

theorem nest_probes (ha : a ∈ levels) :
    (c.face μ .upper).probes a ⊆ (c.face μ .wide).probes a := by
  intro b hb
  rcases hb with base|wind
  · have h := r.nest_pocket ha base.2.1
    exact Or.inl ⟨base.1, h, fun q hq =>
      (r.wide.booth ha h).to_wide ((Grip.pace_iff _).mp (base.2.2 q hq).1)⟩
  · cases wind.2.1.2.1

end Register

/-! ## Height and target region -/

section

omit [AxK.Theory] [ArcTheory] [GenericAPI.SizeTheory]

theorem Capture.warm_seat (f : Capture c μ P d x X) (ht : t ∈ mild)
    (h : ¬capped (score c P d x) t) : Settled c.y.hall X x.2 :=
  f.rich.located f.valid d false x
    (.inl (le_of_not_gt fun h' => h ((f.cap ht).mp (cold60 ht h'.le))))

omit [Request] [Design] [Forecast] [Block] [Zoom]
    [Grain] [Peaks] [PiecerAll] [Iron] [Loom] [Facia] [Press] in
theorem mild10 : (0.10 : ℝ) ∈ mild := ⟨by norm_num, by norm_num⟩

theorem Register.hot (r : Register c μ P) (ha : a ∈ levels) (hx : x ∈ (F).hot a) :
    ∃ X, Capture c μ P true x X :=
  (r.address ha hx.1).warm mild10 hx.2

theorem Register.below (r : Register c μ .upper)
    (h : x ∈ (c.face μ .upper).hot 10) : c.y.hall.R x.2 < 0.239 := by
  obtain ⟨X, f⟩ := r.hot topLevel h
  exact (f.warm_seat mild10 h.2).bridge
    (by rcases f.own with e|e <;> rw [e] <;> decide)

omit [Peaks] [PiecerAll] [Iron] [Press] in
theorem pocket_small (hx : x ∈ (F).pocket a) :
    |radius x.2 - 3| ≤ 0.30 := by
  simpa only [real_decimal] using hx.2.1 0.30 (by norm_num)

theorem Register.target (r : Register c μ P) (hx : x ∈ (F).pocket 10) :
    c.y.hall.floor x.2 ≤ 0.2 := by
  unfold Hall.floor
  refine max_le ?_ (le_trans (b := -1) ?_ (by norm_num))
  · change |radius x.2 - 3| * 4 - 1 ≤ _
    ksolve [pocket_small hx]
  · have B := r.booth topLevel hx
    cases P with
    | lower =>
      exact (r.harbor x.1).off ⟨B.paid, B.hood rfl⟩
    | wide =>
      exact ((r.sealed.shore x.1).wide hx.1).2.2
    | upper =>
      exact ((r.sealed.shore x.1).wide (r.nest topLevel hx.1)).2.2

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wax
