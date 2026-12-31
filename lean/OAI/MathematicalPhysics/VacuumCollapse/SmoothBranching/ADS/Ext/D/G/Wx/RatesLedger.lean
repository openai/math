module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx.RatesField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Bands
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealLinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.GRatesBaton
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Rates arithmetic and basic geometry of probes

Background for the variable-width proof in ADS `dann` (cf. F.C).
Recall that widths in this part of the code are given by
**prices** — in particular *lower* values give *broader* probes.

This file:

* Base rates comparisons, warm, activation and day. For use also
  in sector motion calculations.
* Paying for coordinate changes, including overheads of the axial
  rotation.
* Sky proof: the ambient zone, raw probe motion and holomorphy of
  the chart along probes. Later files treat the interaction with
  the scalloped roofs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped XPay RealLinear

open ZoomCalc T.Glide

variable [Request] [Design] [Forecast] [Zoom]

/-! ## Arithmetic in zoom units

Constant order comparisons here are fed to linear arithmetic, e.g.
for comparing with the variable depth price.
-/

section
variable (y : Slip)

abbrev baseRate := y.nextDialPrices.W
abbrev capRate := y.nextDialPrices.δ
abbrev overhead := y.f / y.page.v 244.95

abbrev fee (i : Band y.page) := y.f * i.scale
abbrev feeGap (i : Band y.page) := y.f * i.gap
abbrev scopeFee (i : Band y.page) := y.f * i.scope
abbrev slackFee := y.f * Spice.slack y.page

abbrev passRate := y.x * c 170
abbrev daySlack := y.f / y.page.v 241.1
abbrev dayTime := y.x * y.page.v 237

theorem baseRate_eq : baseRate y = Depth.W y.x := rfl
theorem capRate_eq : capRate y = y.f * db y.page := rfl
theorem turnCost_eq :
    y.nextDialPrices.Δ = y.f * Dial.room y.page := rfl

theorem f_pos : 0 < y.f := by xpay y.pos []

/-- Main separation estimates, from cheapest to least cheap.
In particular the overhead of chart units, and even the aperture
step price, are negligible in comparison to all our times;
and we pay activation slack from the day slack. -/
private theorem separation :
    0 < overhead y ∧
    10^9 * overhead y < y.nextDialPrices.Δ ∧
    10^9 * y.nextDialPrices.Δ < extra y ∧
    10^9 * extra y < slackFee y ∧
    10^9 * slackFee y < daySlack y ∧
    10^9 * daySlack y < baseRate y ∧
    10^9 * baseRate y < passRate y ∧
    10^9 * passRate y < y.x * y.page.v 230 ∧
    10^9 * (y.x * y.page.v 230) < activeTime y ∧
    10^9 * activeTime y < dayTime y ∧
    10^9 * dayTime y < capRate y := by
  rw [baseRate_eq, capRate_eq, turnCost_eq]
  xpay y.pos []

theorem spacing :
    0 < overhead y ∧ 10^9 * overhead y < extra y ∧
    10^9 * extra y < baseRate y ∧ 10^9 * baseRate y < capRate y := by
  rlinear [separation y]

theorem extra_pos : 0 < extra y := by rlinear [spacing y]
theorem base_pos : 0 < baseRate y := by rlinear [spacing y]
theorem cap_pos : 0 < capRate y := by rlinear [spacing y]

theorem toll :
    y.nextDialPrices.χ = overhead y ∧
    0 < overhead y ∧ 10^9 * overhead y < y.nextDialPrices.Δ ∧
    10^9 * y.nextDialPrices.Δ < extra y :=
  ⟨by
    change y.f * (1 / (y.page.v _ : ℝ)) = _
    rw [← mul_div_assoc, mul_one],
    (separation y).1, (separation y).2.1, (separation y).2.2.1⟩

theorem amounts :
    0 < extra y ∧ 10^9 * extra y < slackFee y ∧
    10^9 * slackFee y < daySlack y ∧ 10^9 * daySlack y < baseRate y ∧
    10^9 * baseRate y < activeTime y ∧
    10^9 * activeTime y < dayTime y ∧ 10^9 * dayTime y < capRate y := by
  rlinear [separation y]

theorem early :
    10^9 * baseRate y < passRate y ∧
    10^9 * passRate y < y.x * y.page.v 230 ∧
    10^9 * (y.x * y.page.v 230) < activeTime y :=
  let ⟨_,_,_,_,_,_,a,b,c',_⟩ := separation y
  ⟨a,b,c'⟩

theorem zero_fee : fee y 0 = baseRate y / 2 := by
  unfold fee
  rw [Band.scale_zero, baseRate_eq]
  apply le_antisymm <;> xpay y.pos []

theorem zero_scope : scopeFee y 0 = activeTime y - slackFee y / 2 := by
  unfold scopeFee
  rw [Band.scope_zero, activeTime, mul_add _ (Spice.first _), ← mul_div_assoc]
  exact (add_sub_cancel_right ..).symm

theorem fee_strict : StrictMono (fee y) :=
  fun _ _ lt => mul_lt_mul_of_pos_left (Band.scale_strict lt) (f_pos y)

theorem scope_strict : StrictMono (scopeFee y) :=
  fun _ _ lt => mul_lt_mul_of_pos_left (Band.scope_strict lt) (f_pos y)

variable (i : Band y.page)

theorem plus : scopeFee y i = fee y i + feeGap y i := by
  rw [scopeFee, ← i.scope_eq, mul_add]

theorem tail (h : i ≠ 0) : 10^9 * feeGap y i < daySlack y := by
  apply lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (i.aux_bounds h).1 (f_pos y).le) (by norm_num))
  xpay y.pos []

theorem fees :
    baseRate y / 2 ≤ fee y i ∧
    scopeFee y i = fee y i + feeGap y i ∧
    scopeFee y i ≤ capRate y ∧
    activeTime y - slackFee y / 2 ≤ scopeFee y i ∧
    10^9 * slackFee y < feeGap y i ∧
    feeGap y i ≤ activeTime y := by
  refine ⟨(zero_fee y).symm.trans_le ((fee_strict y).monotone (Fin.zero_le i)), plus ..,
    mul_le_mul_of_nonneg_left i.scope_le_db (f_pos y).le,
    (zero_scope y).symm.trans_le ((scope_strict y).monotone (Fin.zero_le i)),
    lt_trans ?_ (mul_lt_mul_of_pos_left i.gap_bounds.1 (f_pos y)),
    (mul_le_mul_of_nonneg_left i.gap_bounds.2 (f_pos y).le).trans ?_⟩ <;>
    xpay y.pos []

theorem fee_bounds :
    0 < extra y ∧ 10^9 * extra y < baseRate y ∧
    baseRate y / 2 ≤ fee y i ∧
    fee y i + 10^9 * extra y < capRate y := by
  rlinear [fees y i, amounts y]

theorem active_ang :
    (activeGauge y i).ang = scopeFee y i + slackFee y :=
  mul_add ..

end

/-! ## Rates of the probes -/

def Modest (y : Slip) (g : Gauge) : Prop :=
  0.76 * baseRate y ≤ g.time ∧ g.time ≤ g.pass ∧
  g.pass ≤ 0.001 * capRate y ∧
  g.time + extra y ≤ g.ang ∧ g.ang ≤ 1.001 * capRate y

variable {y : Slip} {g : Gauge} {x z : K}

theorem Modest.bounds (h : Modest y g) :
    0.76 * baseRate y ≤ g.time ∧ g.time ≤ g.pass ∧
    g.pass ≤ 0.001 * capRate y ∧
    g.time + extra y ≤ g.ang ∧ g.ang ≤ 1.001 * capRate y := h

theorem Modest.legit (h : Modest y g) (k : Wx.kappa y x / 2 + extra y ≤ g.ang) :
    Legit y g x := ⟨h.1,h.2.2.2.1,k⟩

theorem Legit.bounds (h : Legit y g x) :
    0.76 * baseRate y ≤ g.time ∧ g.time + extra y ≤ g.ang ∧
    Wx.kappa y x / 2 + extra y ≤ g.ang :=
  ⟨h.lower,h.width,h.kappa⟩

theorem Legit.less (h : Legit y g x) (k : Wx.kappa y z ≤ Wx.kappa y x) :
    Legit y g z :=
  ⟨h.lower,h.width,by rlinear [h.kappa,k]⟩

section
variable (y)

theorem warmRate_bounds (x : K) :
    warmRate y x ∈ Set.Icc (0.78 * baseRate y) (capRate y + extra y) := by
  unfold warmRate
  rlinear [spacing y, kappa_le y x]

theorem modest_warm {A} (h : A ∈ Set.Icc (0.78 * y.nextDialPrices.W)
    (max (0.78 * y.nextDialPrices.W) (y.nextDialPrices.δ + extra y))) :
    Modest y (warmGauge y A) := by
  change 0.76 * baseRate y ≤ 0.76 * baseRate y ∧
    0.76 * baseRate y ≤ passRate y ∧ passRate y ≤ 0.001 * capRate y ∧
    0.76 * baseRate y + extra y ≤ A ∧ A ≤ 1.001 * capRate y
  rlinear [amounts y, early y, h]

theorem standard_warm (x : K) :
    Legit y (warmGauge y (warmRate y x)) x :=
  let h := warmRate_bounds y x
  (modest_warm y ⟨h.1,h.2.trans (le_max_right ..)⟩).legit (le_max_right ..)

variable (i : Band y.page)

theorem active_times :
    (activeGauge y i).time = activeTime y ∧ (activeGauge y i).pass = activeTime y :=
  ⟨rfl,rfl⟩

theorem modest_active : Modest y (activeGauge y i) := by
  unfold Modest
  rw [(active_times y i).1, (active_times y i).2, active_ang]
  rlinear [fees y i, amounts y]

theorem legit_active (h : kappa y x ≤ 2 * scopeFee y i) :
    Legit y (activeGauge y i) x := by
  apply (modest_active y i).legit
  rw [active_ang]
  rlinear [h, amounts y]

theorem wider_active (h : kappa y x ≤ 2 * scopeFee y i) :
    Wider (warmGauge y (warmRate y x)) (activeGauge y i) where
  time := (modest_active y i).1
  pass := by
    change passRate y ≤ activeTime y
    rlinear [early y, base_pos y]
  ang := max_le (by
      rw [active_ang]
      rlinear [fees y i, amounts y])
    (legit_active y i h).kappa
  axial _ := trivial

end

section
variable {T B : ℝ} (d : Day y T B)
include d

theorem Day.bounds :
    T ∈ Set.Icc (0.8 * dayTime y) (2 * dayTime y) ∧
    B ∈ Set.Icc (0.8 * daySlack y) (2 * daySlack y) :=
  ⟨d.time,d.width⟩

theorem Day.modest : Modest y (dayGauge y T B) := by
  change 0.76 * baseRate y ≤ T ∧ T ≤ T ∧ T ≤ 0.001 * capRate y ∧
    T + extra y ≤ capRate y + B ∧ capRate y + B ≤ 1.001 * capRate y
  rlinear [amounts y, d.bounds]

theorem Day.legit (x) : Legit y (dayGauge y T B) x := by
  apply d.modest.legit
  change _ ≤ capRate y + B
  rlinear [amounts y, d.bounds, kappa_le y x]

theorem Day.room (i : Band y.page) :
    (activeGauge y i).ang + 10000 * feeGap y i ≤ (dayGauge y T B).ang := by
  rw [active_ang]
  change _ ≤ capRate y + B
  by_cases e : i = 0
  · subst i
    rw [zero_scope]
    rlinear [amounts y, (fees y 0).2.2.2.2.2, d.bounds]
  · rlinear [amounts y, (fees y i).2.2.1, tail y i e, d.bounds]

theorem Day.wider (i : Band y.page) :
    Wider (activeGauge y i) (dayGauge y T B) :=
  have t : activeTime y ≤ T := by rlinear [amounts y, d.bounds]
  ⟨t,t,by
    have p : 0 < feeGap y i := mul_pos (f_pos y) i.gap_pos
    rlinear [d.room i, p], id⟩

theorem Day.covers (down) :
    Covers (active y down) (day y T B) := by
  rintro _ rfl _ h
  refine ⟨_, ⟨Band.last y.page,rfl⟩, ⟨h,?_⟩, d.wider _, rfl⟩
  intro j eq
  exact (j.scale_bounds.2.ne (eq.trans Band.scope_last)).elim

end

/-! ## Ambient zone -/

section
variable (y)

theorem H_large : 10^15 * y.nextDial.W < y.nextDial.Hdiam := by
  have bound : 10^15 < (c 42 : ℝ) / 2 := by xpay []
  have h := K.real_strictMono bound
  rw [map_pow, map_ofNat, map_div₀, map_natCast, map_ofNat] at h
  exact mul_lt_mul_of_pos_right h (mon_pos _)

theorem H_pos : 0 < y.nextDial.Hdiam :=
  lt_trans (mul_pos (by positivity) (mon_pos _)) (H_large y)

theorem H_exact : ExactPrice (baseRate y) y.nextDial.Hdiam := by
  have e : ExactPrice 0 (K.real ((c 42 : ℝ)/2)) :=
    ExactPrice.real (ne_of_gt (by xpay []))
  rw [map_div₀, map_natCast, map_ofNat] at e
  exact zero_add (baseRate y) ▸ e.mul (ExactPrice.mon _)

private theorem outer_exact :
    ExactPrice (baseRate y) (2.5 * y.nextDial.Hdiam) :=
  zero_add (baseRate y) ▸ ExactPrice.mul (by zprice []) (H_exact y)

end

theorem field_price (hx : x ∈ field y) : Price (baseRate y) x :=
  price_abs_iff.mp (Fuzzy.price hx (abs_nonneg _) (outer_exact y).price)

theorem field_floor (hx : x ∈ field y) : baseRate y ≤ kappa y x :=
  (le_kappa y).mpr ⟨by rlinear [spacing y], field_price hx⟩

theorem field_wide (hx : x ∈ field y) (d : High (baseRate y) (z - x)) : z ∈ field y :=
  Fuzzy.perturb hx (outer_exact y).low (d.of_abs_le (abs_abs_sub_abs_le_abs_sub ..))

/-- Below the quiet chart width with room to spare. -/
theorem Climate.regular {b} (h : Climate y b) : b.Regular (overhead y) :=
  let ⟨_,hw,k⟩ := h
  k.mono hw

omit [Request] [Design] [Forecast] in
private theorem low_pos {x : K} {w} (h : Pos w x) : Low w x := by
  zprice [h.pos, h.inv]

namespace Climate
variable {b : Ann K} (h : Climate y b)
include h

theorem quiet (hx : x ∈ field y) :
    |x| ≤ b.a * b.quiet / 2 := by
  have a := h.regular
  have l : Low (overhead y + overhead y) (b.a * b.quiet / 2) := by
    zprice [low_pos a.a, low_pos a.quiet]
  have d := ((field_price hx).high
    (by rlinear [spacing y])).abs_lt l
  rw [abs_of_pos (div_pos (mul_pos a.a.pos a.quiet.pos) (by norm_num))] at d
  exact d.le

theorem band {p : KV 4} (hp : p 2 ∈ field y) :
    p ∈ b.pocketBand :=
  Door.band h.regular (h.quiet hp)

theorem tube {q : KV 4} (hq : b.level q ∈ field y) :
    q ∈ b.tube :=
  Door.tube h.regular (h.quiet hq)

theorem chart [ArcTheory] :
    ShiftRate (2 * overhead y) b.pocketBand b.pocketChart := by
  rw [two_mul]
  exact Geo.Mer.rate h.regular

end Climate

/-! ## Pocket boxes -/

variable {p q : KV 4}

abbrev widths (y : Slip) (g : Gauge) (x : K) : Fin 4 → ℝ :=
  ![g.time,g.time,g.ang + kappa y x / 2,g.ang]

section
omit [Request] [Design] [Forecast] in
theorem mem_box_four {a b c d : ℝ} :
    q ∈ box ![a,b,c,d] p ↔
      High a (q 0 - p 0) ∧ High b (q 1 - p 1) ∧
      High c (q 2 - p 2) ∧ High d (q 3 - p 3) :=
  ⟨fun h => ⟨h 0,h 1,h 2,h 3⟩, fun h i => by
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2⟩

omit [Request] [Design] [Forecast] in
theorem mem_box_three {a b c : ℝ} {p q : KV 3} :
    q ∈ box ![a,b,c] p ↔
      High a (q 0 - p 0) ∧ High b (q 1 - p 1) ∧ High c (q 2 - p 2) :=
  ⟨fun h => ⟨h 0,h 1,h 2⟩, fun h i => by
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2⟩

omit [Request] [Design] [Forecast] [Zoom] in
theorem four_le {a b c d r : ℝ} :
    (∀ i, ![a,b,c,d] i ≤ r) ↔ a ≤ r ∧ b ≤ r ∧ c ≤ r ∧ d ≤ r := by
  simp [Fin.forall_fin_succ]

omit [Request] [Design] [Forecast] [Zoom] in
theorem le_four {a b c d r : ℝ} :
    (∀ i, r ≤ ![a,b,c,d] i) ↔ r ≤ a ∧ r ≤ b ∧ r ≤ c ∧ r ≤ d := by
  simp [Fin.forall_fin_succ]

omit [Request] [Design] [Forecast] in
theorem box_disc {n : ℕ} {w : Fin n → ℝ} {r} {p : KV n} (h : ∀ i, r ≤ w i) :
    box w p ⊆ disc r p :=
  (box_anti h).trans (box_const _).subset

end

theorem Modest.max_width (m : Modest y g) (x : K) :
    ∀ i, widths y g x i ≤ 2.01 * capRate y :=
  four_le.mpr (by rlinear [m.bounds.2, spacing y, kappa_le y x])

theorem Modest.min_width (m : Modest y g) (hx : x ∈ field y) :
    ∀ i, g.time ≤ widths y g x i :=
  le_four.mpr (by rlinear [m.bounds, spacing y, field_floor hx])

theorem Legit.min_width (m : Legit y g x) (hx : x ∈ field y) :
    ∀ i, g.time ≤ widths y g x i :=
  le_four.mpr (by rlinear [m.bounds, spacing y, field_floor hx])

theorem kappa_move (h : Legit y g x)
    (d : High (g.ang + kappa y x / 2) (z - x)) :
    kappa y z = kappa y x :=
  kappa_congr y (d.mono (by rlinear [h.kappa, extra_pos y]))

/-- Depth rate preserved even with legitimacy granted only at the
*destination*. -/
theorem kappa_move' (h : Legit y g z)
    (d : High (g.ang + kappa y x / 2) (z - x)) :
    kappa y z = kappa y x := by
  rcases le_total (kappa y z) (kappa y x) with le|le
  · exact (kappa_move h (d.sub_symm.mono (by rlinear [le]))).symm
  · exact kappa_move (h.less le) d

theorem field_move (hx : x ∈ field y) (h : Legit y g x)
    (d : High (g.ang + kappa y x / 2) (z - x)) :
    z ∈ field y :=
  field_wide hx (d.mono (by rlinear [h.kappa, field_floor hx, extra_pos y]))

theorem warm_stable (hx : x ∈ field y) (d : z ∈ disc (warmWidths y x 2) x) :
    z ∈ field y ∧ warmRate y z = warmRate y x ∧ warmWidths y z = warmWidths y x := by
  have e := kappa_move (standard_warm y x) d
  refine ⟨field_move hx (standard_warm y x) d, ?_⟩
  simp only [warmWidths, warmRate, e, and_self]

theorem Climate.push [ArcTheory] {b} (h : Climate y b)
    (hp : p ∈ b.pocketBand)
    {ww : Fin 4 → ℝ} {r} (r0 : 0 ≤ r)
    (hw : ∀ i, 2 * overhead y + r ≤ ww i) :
    Hol b.pocketChart (box ww p) ∧
      Set.MapsTo b.pocketChart (box ww p) (disc r (b.pocketChart p)) :=
  ⟨(h.chart.hol _ hp).mono
    ((box_disc hw).trans (disc_anti (le_add_of_nonneg_right r0))),
   fun _ hx => h.chart.mapsTo_disc hp r0 (box_disc hw hx)⟩

theorem Climate.warm_push [ArcTheory] {b} (h : Climate y b)
    (hp : p 2 ∈ field y) :
    Hol b.pocketChart (box (warmWidths y (p 2)) p) ∧
    Set.MapsTo b.pocketChart (box (warmWidths y (p 2)) p)
      (disc (0.759 * y.nextDialPrices.W) (b.pocketChart p)) := by
  have margin : 2 * overhead y + 0.759 * baseRate y ≤ 0.76 * baseRate y := by
    rlinear [spacing y]
  apply h.push (h.band hp) (by rlinear [base_pos y])
  exact fun i => margin.trans ((standard_warm y _).min_width hp i)

/-! ## Axial overhead -/

variable {b : Ann K} {A B : K → KV 3}

namespace Climate

variable (h : Climate y b)
include h

theorem unit : ∃ r ∈ Set.Icc (-(2 * overhead y)) (2 * overhead y),
    ExactPrice r b.pocketUnit := by
  obtain ⟨r,p⟩ := exists_exact h.regular.pocketUnit_pos.ne'
  refine ⟨r,?_,p⟩
  rw [Spine.pocketUnit] at p
  have l := h.regular.len
  have a := h.regular.a
  show _ ∧ _
  zprice [p, l.val, low_pos l, a.val, low_pos a]

theorem red : ExactPrice 0 b.red := by
  rw [h.regular.red]
  zprice []

theorem fair_expanded {r} (p : ExactPrice r b.pocketUnit) :
    Fair b g A ↔
    Arc A ∧
    (∀ t ∈ delta, High (g.time + r) (A t 0 - A 0 0)) ∧
    (∀ t ∈ delta, ¬ g.axial → High (g.time + r) (A t 1 - A 0 1)) ∧
    (∀ t ∈ delta, High g.pass (A t 2 - A 0 2)) := by
  have time (x : K) : High g.time (x / b.red / b.pocketUnit) ↔ High (g.time + r) x := by
    zprice [p, h.red]
  have axis (x : K) : High g.time (x * 3 / b.pocketUnit) ↔ High (g.time + r) x := by
    zprice [p]
  exact ⟨fun a => ⟨a.arc,fun _ t => (time _).mp (a.time t),
      fun _ t n => (axis _).mp (a.axis t n),@a.pass⟩,
    fun ⟨c,f,o,i⟩ => ⟨c,fun t => (time _).mpr (f _ t),
      fun t n => (axis _).mpr (o _ t n),fun t => i _ t⟩⟩

theorem fair_nudge (m : Modest y g)
    (a : Fair b g A) (c : Arc B)
    (e : ∀ t ∈ delta, High (capRate y) (B t - A t)) :
    Fair b g B := by
  obtain ⟨r,k,p⟩ := h.unit
  have rates : g.time + r ≤ capRate y ∧ g.pass ≤ capRate y := by
    rlinear [k,m.bounds,spacing y]
  have change {i} {s} (l : s ≤ capRate y) {t} (ht : t ∈ delta)
      (g : High s (A t i - A 0 i)) : High s (B t i - B 0 i) :=
    (((e _ ht).apply i).mono l).sub_trans
      (g.sub_trans (((e _ zero_mem_delta).apply i).mono l).sub_symm)
  obtain ⟨_,t,f,q⟩ := (h.fair_expanded p).mp a
  exact (h.fair_expanded p).mpr ⟨c,
    fun _ ht => change rates.1 ht (t _ ht),
    fun _ ht n => change rates.1 ht (f _ ht n),
    fun _ ht => change rates.2 ht (q _ ht)⟩

theorem fair_tiny (m : Modest y g) (c : Arc B)
    (e : Set.MapsTo B delta (disc (capRate y) (B 0))) :
    Fair b g B :=
  h.fair_nudge m (.const (B 0)) c (fun _ ht => e ht)

theorem fair_move (m : Modest y g) (n : ¬ g.axial) (a : Fair b g A)
    {s} (l : s ≤ g.time - 2 * overhead y) :
    Set.MapsTo A delta (disc s (A 0)) := by
  obtain ⟨r,k,p⟩ := h.unit
  obtain ⟨_,t,f,q⟩ := (h.fair_expanded p).mp a
  have rates : s ≤ g.time + r ∧ s ≤ g.pass := by
    rlinear [k,l,m.bounds.2.1]
  intro _ ht
  rw [← box_const]
  intro i
  fin_cases i
  · exact (t _ ht).mono rates.1
  · exact (f _ ht n).mono rates.1
  · exact (q _ ht).mono rates.2

end Climate

/-! ## Sky theorem -/

theorem Climate.space [ArcTheory] (h : Climate y b) : Airspace y b where
  le_kappa := field_floor
  widen hx _ hz := field_wide hx hz
  band := h.band
  tube := h.tube
  warm_legit _ := standard_warm ..
  warm_eq hx _ := warm_stable hx
  warm_box_chart := h.warm_push
  day_legit := Day.legit
  active_day := Day.covers
  active_move := by
    rintro down _ a p ⟨i,rfl⟩ hp
    have field := hp.zone.1
    have m := modest_active y i
    have l : 2 * overhead y + y.x * y.page.v 230 ≤ (activeGauge y i).time ∧
        0 ≤ y.x * y.page.v 230 := by
      rw [(active_times y i).1]
      rlinear [spacing y, early y]
    obtain ⟨hol,move⟩ := h.push (h.band field) l.2
      (fun j => l.1.trans (m.min_width field j))
    refine ⟨hol hp.arc hp.move, ?_⟩
    intro _ _ ht
    exact High.pair (h.fair_move m id hp.fair (by rlinear [l.1]) ht) (move (hp.move ht))

omit [Request] [Design] [Forecast] [Zoom] in
theorem skyTheory [ArcTheory] : SkyTheory where
  air h := h.space

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.G.Wx.skyTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wx
