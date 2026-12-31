module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Doors
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.RepairTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Prices and depths for the deep extension

Wake depths and their ordering; margins for applying the sharp widths.
The length proofs and the mask toolkit here are for repeated localization
to strips and their halos. In particular:

* `Calibrated.lengths`, a single hint for `doors`.
* `rwth`, cheap enough for the level-geometry arguments.
* `Center` for width tests in the pocket chart.
* `Run`, `Strip` for ramp operations including holomorphy in pocket
  variables without paying the full radial width in every variable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Doors XPay
open Ultra ZoomCalc Silo
open scoped Matrix

/-! ## Elementary comparisons -/

section
variable [Zoom]

private theorem mon_nat (n : ℕ) (x : ℝ) : mon x ^ n = mon (x * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, mon_add]

/-- Scaling by a limited nonzero number of the same price as one. -/
theorem times {a b : K} {p} (h : ExactPrice p b) (k : ExactPrice 0 a) :
    ExactPrice p (a * b) :=
  zero_add p ▸ k.mul h

theorem numeral (n : ℕ) [n.AtLeastTwo] :
    ExactPrice 0 (OfNat.ofNat n : K) := by
  rw [← map_ofNat K.real]
  exact ExactPrice.real (NeZero.ne _)

theorem ten (n : ℕ) : ExactPrice 0 ((10:K)^n) :=
  mul_zero (n : ℝ) ▸ (numeral 10).pow n

theorem decimal {m n : ℕ} (h : m ≠ 0) :
    ExactPrice 0 (OfScientific.ofScientific m true n : K) := by
  rw [NNRatCast.ofScientific_eq_ite]
  simp only [ite_true, NNRat.cast_divNat, Nat.cast_pow, Nat.cast_ofNat]
  have exact : ExactPrice 0 (m:K) := by
    simpa using ExactPrice.real (show (m:ℝ) ≠ 0 by positivity)
  exact sub_self (0:ℝ) ▸ exact.div (ten n)

theorem narrower {a b : K} {p q : ℝ} (ha : Price p a) (hb : Low q b)
    (pos : 0 < b) (h : q < p) :
    a < b :=
  (le_abs_self a).trans_lt (((ha.high h).abs_lt hb).trans_eq (abs_of_pos pos))

theorem tiny {a b : K} {p q : ℝ} (ha : ExactPrice p a) (hb : Low q b)
    (pos : 0 < b) (h : q < p) :
    10^30 * a ≤ b :=
  (narrower (times ha (ten 30)).price hb pos h).le

theorem low {a : K} {p} (h : T.Glide.Pos p a) : Low p a := by
  simpa only [neg_neg, inv_inv] using h.inv.inv (inv_ne_zero h.pos.ne')

end

/-! ## Wake lengths -/

variable [Request] [Design] [Forecast] [Zoom]

section
variable (e : Era)

abbrev dW := Depth.W e.y.x
abbrev da := Depth.lip e.y.x
def du := if e.pb then e.da else e.y.x * (e.β + 0.05 * e.w)
def dL :=
  2 * (if e.pb then e.y.x * Dial.startupWidth e.y.oldPage else e.y.x * db e.y.oldPage)

theorem a_pos : 0 < e.a := mon_pos e.da
theorem a_exact : ExactPrice e.da e.a := .mon _

theorem DL_pos : 0 < e.DL :=
  mul_pos (by positivity) (pow_pos (mon_pos _) 2)

end

namespace Calibrated

variable {e : Era} (h : e.Calibrated)
include h

theorem X_pos : 0 < e.y.X := h.ycut.X.symm ▸ mon_pos _

theorem W_next : e.W = e.y.nextDial.W := by
  change Hall.collar e.y.X = mon e.dW
  rw [h.ycut.X, Hall.collar, mon_nat, neg_mul, ←mon_neg, neg_neg, mon_nat,
    Nat.cast_ofNat]
  rw [mul_comm _ (2:ℝ)]

theorem W_pos : 0 < e.W := h.W_next.symm ▸ mon_pos _
theorem W_exact : ExactPrice e.dW e.W := h.W_next.symm ▸ ExactPrice.mon e.dW

theorem u_exact : ExactPrice e.du e.u := by
  unfold du
  split
  · rename_i k
    rw [h.init k]
    exact times e.a_exact (ten 7)
  · exact h.exit (Bool.eq_false_iff.mpr ‹_›)

theorem DL_exact : ExactPrice e.dL e.DL := by
  have dl : e.dL = 2 * e.y.dialPrices.δ := by
    change _ = 2 * (if (e.y.age == 0) = true then _ else _)
    simp only [dL, beq_iff_eq, h.pb]
  rw [dl]
  refine times ?_ (decimal (by decide))
  simpa only [Nat.cast_ofNat] using! (ExactPrice.mon e.y.dialPrices.δ).pow 2

theorem W_a : 10^30 * e.W ≤ e.a :=
  tiny h.W_exact e.a_exact.low e.a_pos (by xpay e.y.pos [])

theorem a_u : 10^7 * e.a ≤ e.u := by
  cases k : e.pb
  · apply le_of_lt
    exact narrower (times e.a_exact (ten 7)).price (h.exit k).low h.u_pos (by xpay e.y.pos [])
  · exact (h.init k).ge

theorem u_DL : 10^30 * e.u ≤ e.DL :=
  tiny h.u_exact h.DL_exact.low e.DL_pos (by
    unfold dL du
    split <;> xpay e.y.pos [])

theorem DL_quiet : 10^30 * e.DL ≤ e.ann.a * e.ann.quiet :=
  tiny h.DL_exact ((low h.regular.a).mul (low h.regular.quiet))
    (mul_pos h.regular.a.pos h.regular.quiet.pos) (by
      unfold basefee dL
      split <;> xpay e.y.pos [h.ycut.page])

/-- For comparing lengths with `doors [h.lengths,...]`. -/
theorem lengths :
    0 < e.W ∧ 10^30 * e.W ≤ e.a ∧ 10^7 * e.a ≤ e.u ∧ 10^30 * e.u ≤ e.DL ∧
      10^30 * e.DL ≤ e.ann.a * e.ann.quiet :=
  ⟨h.W_pos, h.W_a, h.a_u, h.u_DL, h.DL_quiet⟩

end Calibrated

/-! ## Widths -/

section
variable (e : Era)

/-- Width budget also affordable around all our radial doors.
Smaller than the costs even for plate work, etc. -/
abbrev rwth : ℝ := e.y.x * c 66

/-- Budget for background geometry work. -/
abbrev fee := 10000 * e.basefee

theorem base_pos : 0 < e.basefee := by unfold basefee; xpay e.y.pos []

theorem fee_pos : 0 < e.fee := mul_pos (by positivity) e.base_pos

theorem dL_pos : 0 < e.dL := by
  unfold dL
  split <;> xpay e.y.pos []

theorem du_pos : 0 < e.du := by
  unfold du
  split <;> xpay e.y.pos []

theorem dW_pos : 0 < e.dW := by xpay e.y.pos []

theorem below_rwth : e.dW + e.basefee ≤ e.rwth := by
  unfold basefee
  xpay e.y.pos []

theorem rwth_wd : e.rwth ≤ e.wd := by unfold wd; split <;> xpay e.y.pos []

theorem mv_pos : 0 < e.mv := by unfold mv; split <;> xpay e.y.pos []

theorem mv_wd : e.mv ≤ e.wd := by unfold mv wd; split <;> xpay e.y.pos []

theorem wd_pos : 0 < e.wd := e.mv_pos.trans_le e.mv_wd

theorem tz_mono : Monotone e.tz := by
  intro d d' hd
  unfold tz
  split <;> gcongr

theorem rx_mono : Monotone e.rx := by
  intro d d' hd
  unfold rx
  split <;> gcongr

theorem ry_mono : Monotone e.ry := by
  intro d d' hd
  unfold ry
  split <;> gcongr

theorem tz_ry {d : ℝ} (hd : 0 ≤ d) : e.tz d ≤ e.ry d := by
  unfold tz ry
  have : 0.669 * d ≤ 0.675 * d := by gcongr; norm_num
  split
  · refine max_le_max this (add_le_add ?_ le_rfl)
    gcongr; norm_num
  · exact this.trans (le_max_left ..)

theorem le_rx {d : ℝ} (hd : 0 ≤ d) : d ≤ e.rx d := by
  have : d ≤ 1.08 * d := le_mul_of_one_le_left hd (by norm_num)
  unfold rx
  split
  · exact this.trans (le_max_left ..)
  · exact this

private theorem y_margin {d d' z : ℝ} (h : e.ry d ≤ d - z) (k : d ≤ d') :
    e.ry d' ≤ d' - z := by
  obtain ⟨a, b⟩ := max_le_iff.mp h
  refine max_le (by linarith only [a, k]) ?_
  split at b <;> split
  · linarith only [b, k]
  · contradiction
  · contradiction
  · exact b.trans (sub_le_sub_right k _)

end

theorem Calibrated.chain {e : Era} (h : e.Calibrated) (d) (k : d ∈ Set.Icc e.du e.dW) :
    10 * e.fee ≤ e.tz d ∧ e.tz d ≤ e.ry d ∧ e.ry d ≤ d - 1000000 * e.fee ∧
      d ≤ e.rx d ∧ e.rx d ≤ e.wd - e.fee := by
  have hd := e.du_pos.le.trans k.1
  refine ⟨le_trans ?_ (e.tz_mono k.1), e.tz_ry hd, e.y_margin ?_ k.1, e.le_rx hd,
    (e.rx_mono k.2).trans ?_⟩
  · unfold tz fee basefee du
    split <;> xpay e.y.pos [h.ycut.page]
  · unfold ry fee basefee du
    split <;> xpay e.y.pos [h.ycut.page]
  · unfold rx wd fee basefee
    split <;> xpay e.y.pos [h.ycut.page]

/-! ## Margins in annulus geometry -/

namespace Calibrated

variable {e : Era} (h : e.Calibrated)
include h

theorem W_small {t : K} (ht : Fuzzy (1.0e-9 * e.W) t) : Low e.dW t :=
  ht.low (by doors [h.lengths]) (times h.W_exact (decimal (by decide))).low

theorem DL_large {t : K} (ht : |t| ≤ 10 * e.DL) : Price e.dL t :=
  (times h.DL_exact (numeral 10)).price.of_abs_le (ht.trans (le_abs_self _))

theorem u_large {t : K} (ht : |t| ≤ 10 * e.u) : Price e.du t :=
  (times h.u_exact (numeral 10)).price.of_abs_le (ht.trans (le_abs_self _))

theorem ann_scale :
    10 * e.DL ≤ e.ann.a * e.ann.quiet / 3 ∧
    10 * e.DL ≤ e.ann.a * e.ann.quiet / 2 ∧
    10 * e.DL ≤ e.ann.a * e.ann.wide / 2 := by
  have sn : 10 * e.DL ≤ e.ann.a * e.ann.quiet / 3 := by
    rw [le_div_iff₀' (by positivity), ←mul_assoc, show (3:K) * 10 = 30 by norm_num]
    doors [h.lengths]
  have sb : 10 * e.DL ≤ e.ann.a * e.ann.quiet / 2 := by
    rw [le_div_iff₀' (by positivity), ←mul_assoc, show (2:K) * 10 = 20 by norm_num]
    doors [h.lengths]
  exact ⟨sn, sb, sb.trans <| div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by doors [h.regular.quiet.pos,
      h.regular.quiet_small, h.regular.near_small]) h.regular.a.pos.le) (by positivity)⟩

theorem quiet {x} (hx : |e.level x| ≤ 10 * e.DL) :
    e.ann.Quiet (e.ann.pitch x) :=
  Door.quiet h.regular (hx.trans h.ann_scale.2.1)

theorem near {x} (hx : |e.level x| ≤ 10 * e.DL) :
    e.ann.Near (e.ann.pitch x) :=
  h.regular.quiet_near (h.quiet hx)

theorem tube {x} (hx : |e.level x| ≤ 10 * e.DL) :
    x ∈ e.ann.tube :=
  h.regular.near_wide (h.near hx)

theorem band {p} (hp : |p 2| ≤ 10 * e.DL) :
    p ∈ e.ann.pocketBand :=
  Door.band h.regular (hp.trans h.ann_scale.2.1)

theorem repaired [Warden.RepairTheory] {x} (hx : |e.level x| ≤ 10 * e.DL) :
    e.repair x = e.ann.gCart x :=
  Warden.RepairTheory.central h.regular _ _ (hx.trans h.ann_scale.1)

theorem time (t x) : e.level (AxK.shiftT t x) = e.level x :=
  congrArg e.ann.x (h.regular.pitch_time t x)

theorem rot (t x) : e.level (AxK.rot t x) = e.level x :=
  congrArg e.ann.x (h.regular.pitch_rot t x)

theorem level_lifts : Lifts e.level :=
  LiftsOn.mul (.const _) (h.regular.pitch_lifts.sub (.const _))

theorem chart {p} (hp : p ∈ e.ann.pocketBand) :
    e.level (e.ann.pocketChart p) = p 2 :=
  Door.level_chart h.regular hp

theorem move {x y} (hy : y ∈ disc e.rwth x) :
    High e.dW (e.level y - e.level x) :=
  Door.high_level h.regular (High.mono hy e.below_rwth)

theorem move_lower {x y t} (hy : y ∈ disc e.rwth x)
    (ht : Fuzzy (1.0e-9 * e.W) t) (hx : Fuzzy t (e.level x)) :
    Fuzzy t (e.level y) :=
  hx.perturb_right (h.W_small ht) (h.move hy)

theorem move_upper {x y t} (hy : y ∈ disc e.rwth x)
    (ht : Fuzzy (1.0e-9 * e.W) t) (hx : Fuzzy (e.level x) t) :
    Fuzzy (e.level y) t :=
  hx.perturb (h.W_small ht) (h.move hy)

end Calibrated

/-! ## Pocket tests -/

abbrev widths (e : Era) (d : ℝ) := ![e.tz d, e.tz d, e.rx d, e.ry d]
abbrev ball (e : Era) (v : K) (p : KV 4) (d : ℝ) :=
  disc e.mv v ×ˢ box (e.widths d) p

/-- Center for one of the sharp width tests, allowing also depths
across the seam at the top. -/
structure Center (e : Era) (p : KV 4) (d : ℝ) : Prop where
  ready : e.Calibrated
  lower : Fuzzy (1.0e-9 * e.W) (p 2)
  upper : Fuzzy (p 2) (5 * e.DL)
  exact : ExactPrice d (p 2)

namespace Center

variable {e : Era} {d : ℝ} {p : KV 4} (c : e.Center p d)
include c

theorem pos : 0 < p 2 := by doors [c.ready.lengths, c.lower]

theorem bound : |p 2| ≤ 10 * e.DL := by
  rw [abs_of_pos c.pos]
  doors [c.ready.lengths, c.upper]

theorem band : p ∈ e.ann.pocketBand :=
  c.ready.band c.bound

theorem dL : e.dL ≤ d :=
  (c.ready.DL_large c.bound).le c.exact.low

theorem dW : d ≤ e.dW :=
  c.exact.price.le (c.ready.W_small c.lower)

theorem du (hu : Fuzzy (p 2) (5 * e.u)) : e.du ≤ d :=
  (c.ready.u_large (t := p 2) (by rw [abs_of_pos c.pos]; doors [hu, c.ready.lengths])).le
    c.exact.low

theorem depth_pos : 0 < d := e.dL_pos.trans_le c.dL

theorem change_x {q} (hq : q ∈ box (e.widths d) p) :
    High d (q 2 - p 2) :=
  (hq 2).mono (e.le_rx c.depth_pos.le)

theorem slide {q} (hq : q ∈ box (e.widths d) p) :
    Fuzzy (p 2) (q 2) ∧ Fuzzy (q 2) (p 2) :=
  ⟨(Fuzzy.refl _).perturb_right c.exact.low (c.change_x hq),
   (Fuzzy.refl _).perturb c.exact.low (c.change_x hq)⟩

theorem move {q} (hq : q ∈ box (e.widths d) p) : e.Center q d := by
  obtain ⟨pq, qp⟩ := c.slide hq
  exact ⟨c.ready, c.lower.trans pq, qp.trans c.upper,
    ⟨qp.price (pq.pos c.pos).le c.exact.price, pq.low c.pos.le c.exact.low⟩⟩

/-- The level in the whole pocket box can move only by a relative infinitesimal. -/
theorem levels {q} (hq : q ∈ box (e.widths d) p) :
    Fuzzy (p 2) (e.level (e.ann.pocketChart q)) ∧
      Fuzzy (e.level (e.ann.pocketChart q)) (p 2) := by
  rw [c.ready.chart (c.move hq).band]
  exact c.slide hq

/-- For using a single width. -/
theorem into (hu : Fuzzy (p 2) (5 * e.u)) :
    box (e.widths d) p ⊆ disc (e.tz d) p := by
  obtain ⟨_, k, l, j, _⟩ := c.ready.chain d ⟨c.du hu, c.dW⟩
  have ry : e.ry d ≤ d :=
    l.trans (sub_le_self _ (mul_nonneg (by positivity) e.fee_pos.le))
  intro q hq
  apply high_pi_iff.mpr
  intro i
  apply (hq i).mono
  fin_cases i
  · exact le_refl _
  · exact le_refl _
  · exact k.trans (ry.trans j)
  · exact k

end Center

/-! ## Level masks -/

/-- A radial mask switching on over part of the wake. -/
def ramp (e : Era) (l r : K) (x : KV 4) :=
  K.smoothTransition ((e.level x - l) / (r - l))

structure Run (e : Era) (l r : K) : Prop where
  ready : e.Calibrated
  lower : 1.0e-9 * e.W ≤ l
  gap : ¬ Fuzzy r l
  upper : r ≤ 10 * e.DL

namespace Run

variable {e : Era} {l r : K} (h : e.Run l r)
include h

theorem pos : 0 < l := by doors [h.lower, h.ready.lengths]

theorem lt : l < r :=
  lt_of_not_ge (fun a => h.gap (.of_le a))

theorem low_sub {d} (hr : Low d r) : Low d (r-l) := by
  intro a
  exact h.gap ((Fuzzy.refl _).perturb_right hr (by rw [←neg_sub]; exact a.neg))

theorem zero {x} (hx : e.level x ≤ l) : e.ramp l r x = 0 :=
  K.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr h.lt.le))

theorem one {x} (hx : r ≤ e.level x) : e.ramp l r x = 1 :=
  K.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr h.lt)).mpr (sub_le_sub hx le_rfl))

theorem time (t x) : e.ramp l r (AxK.shiftT t x) = e.ramp l r x := by
  rw [ramp, ramp, h.ready.time]

theorem rot (t x) : e.ramp l r (AxK.rot t x) = e.ramp l r x := by
  rw [ramp, ramp, h.ready.rot]

theorem width [Warden.RepairTheory] : UniformZ e.rwth (e.ramp l r) := by
  have hr : Low e.dW r := h.ready.W_small (.of_le (h.lower.trans h.lt.le))
  have k : |l| ≤ 10 * e.DL := (abs_of_pos h.pos).trans_le (h.lt.le.trans h.upper)
  have j : |l + (r-l)| ≤ 10 * e.DL := by
    rw [add_sub_cancel, abs_of_pos (h.pos.trans h.lt)]
    exact h.upper
  obtain ⟨_, _, a⟩ := h.ready.ann_scale
  have m := Warden.RepairTheory.ramp h.ready.regular (k.trans a) (j.trans a) e.dW_pos.le
    (h.low_sub hr).inv
  exact ⟨m.lifts, fun x => (m.hol x).mono (disc_anti (by unfold basefee; xpay e.y.pos []))⟩

/-- Sharp widths: use pocket radial translation, rather than
feeding a Cartesian width through the chart. -/
theorem wx [ArcTheory] [ElemTheory] {p d} (c : e.Center p d) (v : K) :
    Hol (fun z => e.ramp l r (e.ann.pocketChart z.2)) (e.ball v p d) := by
  by_cases hu : Fuzzy (p 2) r
  · have f : Hol (fun z => e.level (e.ann.pocketChart z.2)) (e.ball v p d) :=
      (Hol.id.snd.apply 2).congr (fun _ hz => (c.ready.chart (c.move hz.2).band).symm)
    have g : Hol (fun z => (e.level (e.ann.pocketChart z.2)-l)/(r-l)) (e.ball v p d) := by
      simp only [div_eq_mul_inv]
      exact (f.sub (.const _)).mul (.const _)
    refine (hol_smoothTransition ((p 2-l)/(r-l))).comp g (fun z hz => ?_)
    change High 0 (_ - _)
    rw [←sub_div, sub_sub_sub_cancel_right, c.ready.chart (c.move hz.2).band]
    exact sub_self d ▸ (c.change_x hz.2).div (h.low_sub (hu.low c.pos.le c.exact.low))
  · refine (Hol.const 1).congr (fun z hz => (h.one ?_).symm)
    exact le_of_not_gt (fun a => hu ((c.levels hz.2).1.trans_right a.le))

end Run

theorem ramp_price (e : Era) (l r x) : Price 0 (e.ramp l r x) :=
  Price.smoothTransition _

/-- Mask of a radial strip. -/
def strip (e : Era) (a b c d : K) (x : KV 4) :=
  e.ramp a b x - e.ramp c d x

/-- Conditions on the four levels for a strip, with some extra room
in the given window. -/
structure Strip (e : Era) (l r a b c d : K) : Prop where
  low : e.Run a b
  high : e.Run c d
  gap : b ≤ c
  left : ¬ Fuzzy a l
  right : ¬ Fuzzy r d

theorem strip_price (e : Era) (a b c d x) : Price 0 (e.strip a b c d x) :=
  (e.ramp_price ..).sub (e.ramp_price ..)

namespace Strip

variable {e : Era} {l r a b c d : K} (s : e.Strip l r a b c d)
include s

theorem below {x} (hx : e.level x ≤ a) : e.strip a b c d x = 0 := by
  rw [strip, s.low.zero hx, s.high.zero (hx.trans (s.low.lt.le.trans s.gap)), sub_self]

theorem above {x} (hx : d ≤ e.level x) : e.strip a b c d x = 0 := by
  rw [strip, s.low.one (s.gap.trans (s.high.lt.le.trans hx)), s.high.one hx, sub_self]

theorem one {x} (hx : x ∈ e.win b c) : e.strip a b c d x = 1 := by
  rw [strip, s.low.one hx.1, s.high.zero hx.2, sub_zero]

theorem time (t x) : e.strip a b c d (AxK.shiftT t x) = e.strip a b c d x := by
  rw [strip, s.low.time, s.high.time]
  rfl

theorem rot (t x) : e.strip a b c d (AxK.rot t x) = e.strip a b c d x := by
  rw [strip, s.low.rot, s.high.rot]
  rfl

theorem inside {x} (hx : e.strip a b c d x ≠ 0) :
    a < e.level x ∧ e.level x < d :=
  ⟨lt_of_not_ge (fun h => hx (s.below h)), lt_of_not_ge (fun h => hx (s.above h))⟩

theorem win {x} (hx : e.strip a b c d x ≠ 0) :
    x ∈ e.win l r := by
  doors [s.inside hx, s.left, s.right]

/-- A little margin for extending holomorphy with a strip mask. -/
theorem touch {x y} (hy : y ∈ disc e.rwth x) (hz : e.strip a b c d y ≠ 0) :
    x ∈ e.win l r := by
  have hx : x ∈ disc e.rwth y := by
    show High _ _
    rw [←neg_sub]
    exact High.neg hy
  obtain ⟨ya, yd⟩ := s.inside hz
  have xa := s.low.ready.move_lower hx (.of_le s.low.lower) (.of_le ya.le)
  have xd := s.high.ready.move_upper hx
    (.of_le (s.high.lower.trans s.high.lt.le)) (.of_le yd.le)
  doors [s.left, s.right, xa, xd]

theorem width [ArcTheory] [Warden.RepairTheory] :
    UniformZ e.rwth (e.strip a b c d) :=
  ⟨s.low.width.lifts.sub s.high.width.lifts, fun x =>
    (s.low.width.hol x).sub (s.high.width.hol x)⟩

theorem wx [ArcTheory] [ElemTheory] {p z} (k : e.Center p z) (v : K) :
    Hol (fun y => e.strip a b c d (e.ann.pocketChart y.2)) (e.ball v p z) :=
  (s.low.wx k v).sub (s.high.wx k v)

section

variable {X Y : Type} [AddCommGroup Y] [Module K Y] {U : Set X} {j : X → KV 4}
  {f : X → Y}
variable [ArcTheory] [Warden.RepairTheory]

/-- Extension by masking: work within the strip and its margins. -/
theorem lift {R S : Type} [Reps X R] [Reps Y S] [SMul ℝ S] [RepsSMul K ℝ Y S]
    (hj : LiftsOn j U)
    (hf : LiftsOn f {x ∈ U | j x ∈ e.win l r}) :
    LiftsOn (fun x => e.strip a b c d (j x) • f x) U := by
  have k := hj.post s.low.ready.level_lifts
  refine LiftsOn.glue₂
    (.and (.lt (.const l) k) (.lt k (.const r)))
    (.or (.lt k (.const a)) (.lt (.const d) k)) ?_ ?_ ?_
  · intro x _
    rcases lt_or_ge (e.level (j x)) a with h|h
    · exact .inr (.inl h)
    rcases lt_or_ge d (e.level (j x)) with t|t
    · exact .inr (.inr t)
    exact .inl (by doors [h, t, s.left, s.right])
  · exact ((hj.post s.width.lifts).mono (fun _ h => h.1)).smul
      (hf.mono (fun _ h => ⟨h.1, h.2.1.le, h.2.2.le⟩))
  · refine (LiftsOn.const 0).congr (fun x h => ?_)
    rcases h.2 with t|t
    · show (0 : Y) = _
      rw [s.below t.le, zero_smul]
    · show (0 : Y) = _
      rw [s.above t.le, zero_smul]

theorem hol [Prices Y] [Arcs Y] [Cart Y] [Arcs X]
    {z} (hj : Hol j U) (h : Set.MapsTo j U (disc e.rwth z))
    (hf : z ∈ e.win l r → Hol f U) :
    Hol (fun x => e.strip a b c d (j x) • f x) U := by
  by_cases hz : z ∈ e.win l r
  · exact ((s.width.hol z).comp hj h).smul (hf hz)
  · refine (Hol.const 0).congr (fun x hx => ?_)
    have off : e.strip a b c d (j x) = 0 :=
      by_contra fun k => hz (s.touch (h hx) k)
    show (0 : Y) = _
    rw [off, zero_smul]

end

end Strip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Tail.Wax.Era
