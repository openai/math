module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorWheel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The optical band: elementary facts

Scale-free angles. Bounds for phase points. Latitude and momentum
conditions. Covariance of the conjugacy equation KL under changes
of momentum scale and under translations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith

open ZoomCalc
open scoped FastInstances

namespace TS

section Shape
variable {α : Type}

theorem three {P : Fin 3 → Prop} (a : P 0) (b : P 1) (c : P 2) : ∀ i, P i := by
  intro i
  fin_cases i
  · exact a
  · exact b
  · exact c

theorem same {x y : TS α} (t : x.1 = y.1)
    (a : x.2.1 0 = y.2.1 0) (b : x.2.1 1 = y.2.1 1) (c : x.2.1 2 = y.2.1 2)
    (d : x.2.2 0 = y.2.2 0) (e : x.2.2 1 = y.2.2 1) (f : x.2.2 2 = y.2.2 2) :
    x = y :=
  Prod.ext t (Prod.ext (funext (three a b c)) (funext (three d e f)))

@[simp] theorem of_eta (z : TS α) :
    of z.1 (z.2.1 0) (z.2.1 1) (z.2.1 2) (z.2.2 0) (z.2.2 1) (z.2.2 2) = z :=
  same rfl rfl rfl rfl rfl rfl rfl

variable [Field α]

/-! ### Momentum scaling -/

theorem rise_fst (z : TS α) (s : α) : (z.rise s).1 = z.1 := rfl
theorem rise_pos (z : TS α) (s : α) : (z.rise s).2.1 = z.2.1 := rfl
theorem rise_mom (z : TS α) (s : α) : (z.rise s).2.2 = s • z.2.2 := rfl

theorem rise_app (z : TS α) (s : α) (i : Fin 3) :
    (z.rise s).2.2 i = s * (z.2.2 i) := rfl

@[simp] theorem rise_one (z : TS α) : z.rise 1 = z :=
  Prod.ext rfl (Prod.ext rfl (one_smul α z.2.2))

theorem rise_rise (z : TS α) (s t : α) : (z.rise s).rise t = z.rise (t * s) :=
  Prod.ext rfl (Prod.ext rfl (mul_smul t s z.2.2).symm)

theorem foot_rise (z : TS α) (s : α) : (z.rise s).foot = z.foot.rise s :=
  same rfl rfl rfl rfl rfl (mul_zero s).symm rfl

@[simp] theorem foot_foot (z : TS α) : z.foot.foot = z.foot :=
  same rfl rfl rfl rfl rfl rfl rfl

theorem foot_eq {z : TS α} : z.foot = z ↔ z.2.1 1 = 3 ∧ z.2.2 1 = 0 :=
  ⟨fun h => by rw [← h]; exact ⟨rfl, rfl⟩,
    fun h => same rfl rfl h.1.symm rfl rfl h.2.symm rfl⟩

/-- Set the longitudinal momentum to -1 by scaling the momentum. -/
def west (z : TS α) : TS α := z.rise (-z.2.2 0)⁻¹

theorem west_eq {z : TS α} (h : z.2.2 0 ≠ 0) : z.west.2.2 0 = -1 := by
  rw [west, rise_app, inv_neg, neg_mul, inv_mul_cancel₀ h]

theorem west_self {z : TS α} (h : z.2.2 0 = -1) : z.west = z := by
  rw [west, h, neg_neg, inv_one, rise_one]

theorem west_rise (z : TS α) {s : α} (hs : s ≠ 0) :
    (z.rise s).west = z.west := by
  rw [west, rise_rise, rise_app, ← mul_neg, mul_inv_rev, inv_mul_cancel_right₀ hs]
  rfl

end Shape

variable [Zoom] {z : TS K} {s : K}

theorem I_nonneg (z : TS K) : 0 ≤ z.I := K.sqrt_nonneg _

theorem I_sq (z : TS K) :
    z.I ^ 2 = (z.2.2 0 / K.cos (z.2.1 2)) ^ 2 + z.2.2 2 ^ 2 :=
  K.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem I_rise (z : TS K) (hs : 0 ≤ s) : (z.rise s).I = s * z.I := by
  rw [I, rise_app, rise_pos, rise_app, mul_div_assoc, mul_pow, mul_pow, ← mul_add,
    K.sqrt_mul (sq_nonneg s), K.sqrt_sq hs]
  rfl

theorem c_rise (z : TS K) (hs : 0 < s) : (z.rise s).c = z.c := by
  rw [c, rise_app, ← mul_neg, I_rise z hs.le, mul_div_mul_left _ _ hs.ne']
  rfl

theorem v_rise (z : TS K) (hs : 0 < s) : (z.rise s).v = z.v := by
  rw [v, rise_pos, rise_app, mul_left_comm, I_rise z hs.le, mul_div_mul_left _ _ hs.ne']
  rfl

@[simp] theorem u_rise (z : TS K) (s : K) : (z.rise s).u = z.u := rfl

theorem L_rise (z : TS K) (hs : 0 < s) : (z.rise s).L = z.L := by
  rw [L, rise_pos, c_rise z hs, u_rise, v_rise z hs]
  rfl

@[simp] theorem I_foot (z : TS K) : z.foot.I = z.I := rfl
@[simp] theorem c_foot (z : TS K) : z.foot.c = z.c := rfl
@[simp] theorem u_foot (z : TS K) : z.foot.u = z.u := rfl
@[simp] theorem v_foot (z : TS K) : z.foot.v = z.v := rfl
@[simp] theorem L_foot (z : TS K) : z.foot.L = z.L := rfl

theorem py_le (z : TS K) : |z.2.2 2| ≤ z.I := by
  rw [← sq_le_sq₀ (abs_nonneg _) z.I_nonneg, sq_abs, I_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-! ### Latitude and inclination -/

theorem pi_bounds : (3.14 : K) < K.pi ∧ K.pi < (3.142 : K) := by
  have h : (314 : K)/100 < K.pi := by
    have r : (314 : ℝ)/100 < Real.pi := by karith [Real.pi_gt_d4]
    simpa only [K.pi, map_div₀, map_ofNat] using K.real_strictMono r
  have g : K.pi < (3142 : K)/1000 := by
    have r : Real.pi < (3142 : ℝ)/1000 := by karith [Real.pi_lt_d4]
    simpa only [K.pi, map_div₀, map_ofNat] using K.real_strictMono r
  exact ⟨by karith [h], by karith [g]⟩

theorem lat_cos {y : K} (h : |y| < K.pi/2) :
    K.cos y ≤ K.pi/2 - |y| ∧ (K.pi/2 - |y|) ≤ 2 * K.cos y := by
  have p : Reads (K.pi/2) (Real.pi/2) :=
    (Reads.real Real.pi).div (.ofNat 2) (by karith)
  have a := Reads.rep y
  have b := p.sub a.abs
  refine ⟨a.cos.le b ?_, b.le ((Reads.ofNat 2).mul a.cos) ?_⟩
  · filter_upwards [a.abs.ev_lt p h] with i hi
    rw [← Real.cos_abs, ← Real.sin_pi_div_two_sub]
    exact Real.sin_le (sub_nonneg_of_le hi.le)
  · filter_upwards [a.abs.ev_lt p h] with i hi
    rw [← Real.cos_abs, ← Real.sin_pi_div_two_sub]
    have q : (1:ℝ)/2 ≤ 2/Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]
      karith [Real.pi_lt_d4]
    have x := sub_nonneg_of_le hi.le
    change _ ≤ 2 * _
    karith [Real.mul_le_sin x (sub_le_self _ (abs_nonneg _)), q * x]

theorem lat_cos_pos {y : K} (h : |y| < K.pi/2) : 0 < K.cos y := by
  karith [h, (lat_cos h).2]

namespace Crown

variable (h : z.Crown)
include h

theorem cos_pos : 0 < K.cos (z.2.1 2) := lat_cos_pos h.lat

theorem I_pos : 0 < z.I := by
  rw [I, K.sqrt_pos]
  exact add_pos_of_pos_of_nonneg
    (sq_pos_of_ne_zero (div_ne_zero h.west.ne h.cos_pos.ne')) (sq_nonneg _)

theorem c_pos : 0 < z.c := div_pos (neg_pos.mpr h.west) h.I_pos

theorem c_mul : z.c * z.I = -z.2.2 0 := div_mul_cancel₀ _ h.I_pos.ne'

theorem v_mul : z.v * z.I = K.cos (z.2.1 2) * z.2.2 2 := div_mul_cancel₀ _ h.I_pos.ne'

theorem c_sq : z.c ^ 2 + z.v ^ 2 = K.cos (z.2.1 2) ^ 2 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 h.I_pos.ne')
  rw [add_mul, ← mul_pow, ← mul_pow, h.c_mul, h.v_mul, neg_sq,
    I_sq z, mul_add, ← mul_pow, mul_div_cancel₀ _ h.cos_pos.ne', mul_pow]

theorem circle : z.u ^ 2 + z.v ^ 2 + z.c ^ 2 = 1 := by
  rw [add_assoc, add_comm (z.v ^ 2), h.c_sq]
  exact K.sin_sq_add_cos_sq _

theorem c_cos : z.c ≤ K.cos (z.2.1 2) := by
  rw [← sq_le_sq₀ h.c_pos.le h.cos_pos.le, ← h.c_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem c_le : z.c ≤ 1 :=
  h.c_cos.trans (le_trans (le_abs_self _) (K.abs_cos_le_one _))

theorem y_le : |z.2.1 2| ≤ K.pi/2 - z.c := by
  exact le_sub_comm.mpr (h.c_cos.trans (lat_cos h.lat).1)

theorem v_le : |z.v| ≤ 1 := by
  rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow, ← h.circle]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)

theorem c_exact : ExactPrice 0 z.c :=
  ⟨Price.one.of_le h.c_pos.le h.c_le, h.c_low⟩

theorem cos_low : Low 0 (K.cos (z.2.1 2)) :=
  h.c_low.of_abs_le (by rw [abs_of_pos h.c_pos, abs_of_pos h.cos_pos]; exact h.c_cos)

theorem I_exact : ExactPrice 0 z.I := by
  rw [show z.I = -z.2.2 0 / z.c by rw [eq_div_iff h.c_pos.ne', mul_comm, h.c_mul]]
  simpa only [sub_zero] using h.unit.neg.div h.c_exact

theorem py_price : Price 0 (z.2.2 2) :=
  h.I_exact.price.of_abs_le ((py_le z).trans (le_abs_self _))

theorem v_price : Price 0 z.v := Price.one.of_abs_le (by rw [abs_one]; exact h.v_le)

theorem y_price : Price 0 (z.2.1 2) := by
  apply (Price.ofNat 2).of_abs_le
  change _ ≤ |(2:K)|
  apply le_trans _ (le_abs_self _)
  karith [pi_bounds.2, h.lat]

theorem foot : z.foot.Crown :=
  ⟨h.lat, h.west, h.unit, h.c_low⟩

theorem rise (hs : 0 < s) (hp : ExactPrice 0 s) : (z.rise s).Crown := by
  refine ⟨h.lat, mul_neg_of_pos_of_neg hs h.west, ?_, ?_⟩
  · rw [rise_app]
    simpa only [add_zero] using hp.mul h.unit
  · rw [c_rise z hs]
    exact h.c_low

theorem make_west : z.west.Crown :=
  h.rise (inv_pos.mpr (neg_pos.mpr h.west)) (by simpa only [neg_zero] using h.unit.neg.inv)

end Crown

/-- A second constructor using price bounds only (instead of inclination). -/
theorem crown_of_cos (hy : |z.2.1 2| < K.pi/2) (hw : z.2.2 0 < 0)
    (hs : ExactPrice 0 (z.2.2 0)) (hc : Low 0 (K.cos (z.2.1 2)))
    (hp : Price 0 (z.2.2 2)) : z.Crown := by
  refine ⟨hy, hw, hs, ?_⟩
  have hi : 0 < z.I := by
    rw [I, K.sqrt_pos]
    exact add_pos_of_pos_of_nonneg
      (sq_pos_of_ne_zero (div_ne_zero hw.ne hc.ne_zero)) (sq_nonneg _)
  have hi' : Price 0 z.I := by
    have a := hs.price.div hc
    rw [sub_zero] at a
    simpa only [I, mul_zero, zero_div] using ((a.pow 2).add (hp.pow 2)).sqrt
  simpa only [c, sub_zero] using hs.low.neg.div hi' hi.ne'

theorem Crown.nudge (h : z.Crown) {z' : TS K}
    (dy : High 0 (z'.2.1 2 - z.2.1 2))
    (dw : High 0 (z'.2.2 0 - z.2.2 0))
    (dp : High 0 (z'.2.2 2 - z.2.2 2)) :
    z'.Crown := by
  apply crown_of_cos
  · have y := dy.abs_lt h.c_low
    rw [abs_of_pos h.c_pos] at y
    karith [y, h.y_le, abs_sub_abs_le_abs_sub (z'.2.1 2) (z.2.1 2)]
  · have w := dw.abs_lt h.unit.low
    rw [abs_of_neg h.west] at w
    karith [(abs_lt.mp w).2]
  · simpa only [add_sub_cancel] using h.unit.add dw
  · simpa only [add_sub_cancel] using
      h.cos_low.add (dy.of_abs_le (K.abs_cos_sub_cos_le _ _))
  · simpa only [add_sub_cancel] using h.py_price.add dp.price

theorem Crown.near (h : z.Crown) {z' : TS K} (hd : High 0 (z'-z)) : z'.Crown :=
  h.nudge (hd.snd.fst.apply 2) (hd.snd.snd.apply 0) (hd.snd.snd.apply 2)

/-- Common bounds used on various bands. -/
structure Belt (z : TS K) : Prop where
  lat : |z.2.1 2| < K.pi/2
  west_lo : 0.1 ≤ -z.2.2 0
  west_hi : -z.2.2 0 ≤ 3
  c_lo : 0.05 ≤ z.c

private theorem low_of_le {x : K} (h : 0.05 ≤ x) : Low 0 x := by
  intro hx
  have g := (Price.ofNat 20).mul_high hx
  change High (0 + 0) (20*x) at g
  rw [add_zero] at g
  have a := lt_of_le_of_lt (le_abs_self _) g.abs_lt_mon
  rw [mon_zero] at a
  karith [a, h]

theorem Belt.west_abs (h : z.Belt) : |z.2.2 0| ≤ 3 :=
  abs_le.mpr ⟨by karith [h.west_hi], by karith [h.west_lo]⟩

theorem Belt.crown (h : z.Belt) : z.Crown :=
  ⟨h.lat, by karith [h.west_lo],
    ⟨(Price.ofNat 3).of_abs_le (h.west_abs.trans (le_abs_self _)), by
      have g : Low 0 (-z.2.2 0) := low_of_le (by karith [h.west_lo])
      exact neg_neg (z.2.2 0) ▸ g.neg⟩, low_of_le h.c_lo⟩

theorem Belt.cos_lo (h : z.Belt) : 0.05 ≤ K.cos (z.2.1 2) :=
  h.c_lo.trans h.crown.c_cos

theorem Belt.y (h : z.Belt) : |z.2.1 2| ≤ 1.521 := by
  karith [h.crown.y_le, h.c_lo, pi_bounds.2]

theorem Belt.I_lo (h : z.Belt) : 0.1 ≤ z.I := by
  karith [h.west_lo, h.crown.c_mul, h.crown.c_le * z.I_nonneg]

theorem Belt.I_hi (h : z.Belt) : z.I ≤ 60 := by
  karith [h.west_hi, h.crown.c_mul, h.c_lo * z.I_nonneg]

theorem Belt.py (h : z.Belt) : |z.2.2 2| ≤ 60 := z.py_le.trans h.I_hi

theorem Belt.make_west (h : z.Belt) : z.west.Belt := by
  have a := west_eq h.crown.west.ne
  refine ⟨h.lat, by karith [a], by karith [a], ?_⟩
  rw [west, c_rise _ (inv_pos.mpr (neg_pos.mpr h.crown.west))]
  exact h.c_lo

end TS

variable [Zoom]

/-! ## Scaled boxes

A unified treatment of several apertures. Aperture comparisons work
equally in mixed and target coordinates.
-/

namespace Booth
variable (b : Booth K)

/-- Signed radial displacement in band units. `true` is the mixed
setting (about the shifted radius), `false` uses center 3. -/
def rSlot (mixed : Bool) (z : TS K) : K :=
  (bif mixed then z.2.1 1 + b.boost (z.2.1 2) - 3 - b.scale * z.c else z.2.1 1 - 3)
  / b.scale

/-- Scale-free radial momentum in band units. -/
def pSlot (z : TS K) : K :=
  z.2.2 1 / (b.scale * z.I)

end Booth

/-- Bounds for `-pφ`, inclination, and the two normal slots. -/
structure Caliper where
  bot : K
  top : K
  minC : K
  maxR : K
  maxP : K

namespace Caliper

structure Ok (w : Caliper) : Prop where
  bot_lo : 0.1 ≤ w.bot
  bot_hi : w.bot ≤ 1
  top_lo : 1 ≤ w.top
  top_hi : w.top ≤ 3
  c_lo : 0.05 ≤ w.minC
  c_hi : w.minC ≤ 1
  r_lo : 0 ≤ w.maxR
  r_hi : w.maxR ≤ 4
  p_lo : 0 ≤ w.maxP
  p_hi : w.maxP ≤ 0.01

structure Fits (w : Caliper) (b : Booth K) (m : Bool) (z : TS K) : Prop where
  crown : z.Crown
  lo : w.bot ≤ -z.2.2 0
  hi : -z.2.2 0 ≤ w.top
  c : w.minC ≤ z.c
  r : |b.rSlot m z| ≤ w.maxR
  p : |b.pSlot z| ≤ w.maxP

/-- Caliper nested inside another, with margin d. -/
structure FitsIn (w v : Caliper) (d : K) : Prop where
  bot : v.bot + d ≤ w.bot
  top : w.top + d ≤ v.top
  c : v.minC + d ≤ w.minC
  r : w.maxR + d ≤ v.maxR
  p : w.maxP + d ≤ v.maxP

/-- The same figure at a shifted aperture.
Positive means a looser fit is allowed. -/
def widen (w : Caliper) (d : K) : Caliper :=
  ⟨w.bot - d, w.top + d, w.minC - d, w.maxR + d, w.maxP + d⟩

variable {w v : Caliper} {b : Booth K} {m : Bool} {z : TS K} {d : K}

theorem Fits.remap (h : w.Fits b m z) (hw : w.FitsIn v d)
    {b' : Booth K} {m' : Bool} {z' : TS K} (hz : z'.Crown)
    (hp : |z'.2.2 0 - z.2.2 0| ≤ d)
    (hc : |z'.c - z.c| ≤ d)
    (hr : |b'.rSlot m' z' - b.rSlot m z| ≤ d)
    (hn : |b'.pSlot z' - b.pSlot z| ≤ d) :
    v.Fits b' m' z' := by
  have tri {x y a b : K} (hx : |x| ≤ a) (hy : |y-x| ≤ d) (hb : a + d ≤ b) :
      |y| ≤ b := by karith [hx, hy, hb, abs_sub_abs_le_abs_sub y x]
  refine ⟨hz, ?_, ?_, ?_, tri h.r hr hw.r, tri h.p hn hw.p⟩
  · karith [h.lo, hw.bot, (abs_le.mp hp).2]
  · karith [h.hi, hw.top, (abs_le.mp hp).1]
  · karith [h.c, hw.c, (abs_le.mp hc).1]

theorem Fits.mono (h : w.Fits b m z) (hw : w.FitsIn v d) (hd : 0 ≤ d) :
    v.Fits b m z :=
  have e (x : K) : |x-x| ≤ d := by rw [sub_self, abs_zero]; exact hd
  h.remap hw h.crown (e _) (e _) (e _) (e _)

theorem Fits.belt (h : w.Fits b m z) (ok : w.Ok) : z.Belt :=
  ⟨h.crown.lat, ok.bot_lo.trans h.lo, h.hi.trans ok.top_hi, ok.c_lo.trans h.c⟩

theorem fitsIn_widen (w : Caliper) (d : K) : w.FitsIn (w.widen d) d :=
  ⟨(sub_add_cancel _ _).le, le_rfl, (sub_add_cancel _ _).le, le_rfl, le_rfl⟩

theorem FitsIn.mono (h : w.FitsIn v d) {d' : K} (h' : d' ≤ d) : w.FitsIn v d' :=
  have e {x y : K} : x + d ≤ y → x + d' ≤ y := le_trans (by karith [h'])
  ⟨e h.bot, e h.top, e h.c, e h.r, e h.p⟩

theorem FitsIn.trans (h : w.FitsIn v d) {u : Caliper} {e : K}
    (h' : v.FitsIn u e) : w.FitsIn u (d+e) :=
  ⟨by karith [h.bot, h'.bot], by karith [h.top, h'.top], by karith [h.c, h'.c],
   by karith [h.r, h'.r], by karith [h.p, h'.p]⟩

/-! ### The calipers of interest -/

/-- Caliper for `Band`. -/
def fine (e : K) : Caliper :=
  ⟨0.5 + 0.1*e, 2 - 0.1*e, 0.062 + 0.001*e, 0.003 - 0.001*e, 0.003 - 0.001*e⟩

/-- Caliper for `Shore` and `Far`. -/
def broad (e : K) : Caliper :=
  ⟨0.2 + 0.01*e, 2.5 - 0.01*e, 0.0575 + 0.0001*e, 0.006 - 0.0001*e, 0.006 - 0.0001*e⟩

/-- Caliper for `Wide`. -/
def wide (e : K) : Caliper :=
  { broad e with maxR := 3 - 0.01*e }

variable {e e' : K}

theorem fine_ok (he : |e| ≤ 2) : (fine e).Ok := by
  obtain ⟨l,h⟩ := abs_le.mp he
  constructor <;> dsimp only [fine] <;> karith [l, h]

theorem broad_ok (he : |e| ≤ 8) : (broad e).Ok := by
  obtain ⟨l,h⟩ := abs_le.mp he
  constructor <;> dsimp only [broad] <;> karith [l, h]

theorem wide_ok (he : |e| ≤ 8) : (wide e).Ok := by
  have g := broad_ok he
  obtain ⟨l,h⟩ := abs_le.mp he
  refine ⟨g.bot_lo, g.bot_hi, g.top_lo, g.top_hi, g.c_lo, g.c_hi,
    ?_, ?_, g.p_lo, g.p_hi⟩ <;> dsimp only [wide] <;> karith [l, h]

theorem fine_in (h : e' ≤ e) :
    (fine e).FitsIn (fine e') (0.001*(e-e')) := by
  constructor <;> dsimp only [fine] <;> karith [h]

theorem broad_in (h : e' ≤ e) :
    (broad e).FitsIn (broad e') (0.0001*(e-e')) := by
  constructor <;> dsimp only [broad] <;> karith [h]

theorem wide_in (h : e' ≤ e) :
    (wide e).FitsIn (wide e') (0.0001*(e-e')) := by
  constructor <;> dsimp only [wide, broad] <;> karith [h]

theorem fine_broad (h : -2 ≤ e) (g : e' ≤ 8) :
    (fine e).FitsIn (broad e') 0.0002 := by
  constructor <;> dsimp only [fine, broad] <;> karith [h, g]

theorem broad_wide (h : e ≤ 8) : (broad e).FitsIn (wide e) 0 := by
  constructor <;> dsimp only [wide, broad] <;> karith [h]

end Caliper

namespace Booth

variable {b : Booth K} {z : TS K} {e e' : K}
open Caliper

/-! ### Identification of band conditions -/

theorem pSlot_le (hs : 0 < b.scale) (hi : 0 < z.I) (c : K) :
    |b.pSlot z| ≤ c ↔ |z.2.2 1| ≤ c * b.scale * z.I := by
  have p := mul_pos hs hi
  rw [pSlot, abs_div, abs_of_pos p, div_le_iff₀ p, mul_assoc]

theorem rSlot_le (hs : 0 < b.scale) (m : Bool) (z : TS K) (c : K) :
    |b.rSlot m z| ≤ c ↔
      |(bif m then z.2.1 1 + b.boost (z.2.1 2) - 3 - b.scale*z.c else z.2.1 1 - 3)| ≤
        c * b.scale := by
  rw [rSlot, abs_div, abs_of_pos hs, div_le_iff₀ hs]

private theorem caliper_iff (hs : 0 < b.scale) (m : Bool) (z : TS K)
    (w : Caliper) (ok : w.Ok) (y : K) (hy : y ∈ Set.Icc 1.521 1.55) :
    (-z.2.2 0 ∈ Set.Icc w.bot w.top ∧ |z.2.1 2| ≤ y ∧ w.minC ≤ z.c ∧
      |(bif m then z.2.1 1 + b.boost (z.2.1 2) - 3 - b.scale*z.c else z.2.1 1 - 3)| ≤
        w.maxR * b.scale ∧
      |z.2.2 1| ≤ w.maxP * b.scale * z.I) ↔ w.Fits b m z := by
  rw [← rSlot_le hs]
  constructor
  · rintro ⟨a,d,c,r,p⟩
    have l : z.Belt :=
      ⟨by karith [d, hy.2, TS.pi_bounds.1],
        ok.bot_lo.trans a.1, a.2.trans ok.top_hi, ok.c_lo.trans c⟩
    exact ⟨l.crown, a.1, a.2, c, r, (pSlot_le hs l.crown.I_pos _).mpr p⟩
  · exact fun f => ⟨⟨f.lo, f.hi⟩, (f.belt ok).y.trans hy.1, f.c, f.r,
      (pSlot_le hs f.crown.I_pos _).mp f.p⟩

private theorem fine_lat (he : |e| ≤ 2) : 1.54 - 0.001*e ∈ Set.Icc 1.521 1.55 :=
  ⟨by karith [(abs_le.mp he).2], by karith [(abs_le.mp he).1]⟩

private theorem broad_lat (he : |e| ≤ 8) : 1.542 - 0.0001*e ∈ Set.Icc 1.521 1.55 :=
  ⟨by karith [(abs_le.mp he).2], by karith [(abs_le.mp he).1]⟩

theorem band_iff (hs : 0 < b.scale) (he : |e| ≤ 2) :
    z ∈ b.Band e ↔ (fine e).Fits b true z :=
  caliper_iff hs true z _ (fine_ok he) _ (fine_lat he)

theorem shore_iff (hs : 0 < b.scale) (he : |e| ≤ 8) :
    z ∈ b.Shore e ↔ (broad e).Fits b true z :=
  caliper_iff hs true z _ (broad_ok he) _ (broad_lat he)

theorem far_iff (hs : 0 < b.scale) (he : |e| ≤ 8) :
    z ∈ b.Far e ↔ (broad e).Fits b false z :=
  caliper_iff hs false z _ (broad_ok he) _ (broad_lat he)

theorem wide_iff (hs : 0 < b.scale) (he : |e| ≤ 8) :
    z ∈ b.Wide e ↔ (wide e).Fits b false z :=
  caliper_iff hs false z _ (wide_ok he) _ (broad_lat he)

private theorem test_mono (hs : 0 < b.scale) {r : K}
    {w v : Caliper} (h : w.FitsIn v 0)
    {y y' : K} (hy : y ≤ y') :
    (-z.2.2 0 ∈ Set.Icc w.bot w.top ∧ |z.2.1 2| ≤ y ∧ w.minC ≤ z.c ∧
      |r| ≤ w.maxR * b.scale ∧ |z.2.2 1| ≤ w.maxP * b.scale * z.I) →
    (-z.2.2 0 ∈ Set.Icc v.bot v.top ∧ |z.2.1 2| ≤ y' ∧ v.minC ≤ z.c ∧
      |r| ≤ v.maxR * b.scale ∧ |z.2.2 1| ≤ v.maxP * b.scale * z.I) := by
  rcases h with ⟨a,d,c,f,p⟩
  rw [add_zero] at a d c f p
  rintro ⟨⟨l,g⟩,y',hc,hr,hp⟩
  exact ⟨⟨a.trans l, g.trans d⟩, y'.trans hy, c.trans hc,
    hr.trans (mul_le_mul_of_nonneg_right f hs.le),
    hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p hs.le) z.I_nonneg)⟩

private theorem broad_lat_mono (h : e' ≤ e) :
    1.542 - 0.0001*e ≤ 1.542 - 0.0001*e' := by karith [h]

private theorem fine_lat_mono (h : e' ≤ e) :
    1.54 - 0.001*e ≤ 1.54 - 0.001*e' := by karith [h]

theorem band_mono (hs : 0 < b.scale) (h : e' ≤ e) : b.Band e ⊆ b.Band e' :=
  fun _ => test_mono hs ((fine_in h).mono (by karith [h])) (fine_lat_mono h)

theorem shore_mono (hs : 0 < b.scale) (h : e' ≤ e) : b.Shore e ⊆ b.Shore e' :=
  fun _ => test_mono hs ((broad_in h).mono (by karith [h])) (broad_lat_mono h)

theorem far_mono (hs : 0 < b.scale) (h : e' ≤ e) : b.Far e ⊆ b.Far e' :=
  fun _ => test_mono hs ((broad_in h).mono (by karith [h])) (broad_lat_mono h)

theorem wide_mono (hs : 0 < b.scale) (h : e' ≤ e) : b.Wide e ⊆ b.Wide e' :=
  fun _ => test_mono hs ((wide_in h).mono (by karith [h])) (broad_lat_mono h)

theorem band_shore (hs : 0 < b.scale) (he : -2 ≤ e) (he' : e' ≤ 8) : b.Band e ⊆ b.Shore e' := by
  intro z hz
  apply shore_mono hs he'
  rw [shore_iff hs (by rw [abs_of_pos (by karith)])]
  exact ((band_iff hs (by rw [abs_of_neg (by karith), neg_neg])).mp
    (band_mono hs he hz)).mono (fine_broad le_rfl le_rfl) (by karith)

theorem far_wide (hs : 0 < b.scale) (he : |e| ≤ 8) :
    b.Far e ⊆ b.Wide e :=
  fun _ h => (wide_iff hs he).mpr
    (((far_iff hs he).mp h).mono (broad_wide (abs_le.mp he).2) le_rfl)

/-- A typical condition on the shift of radius as a function of latitude. -/
def Modest (b : Booth K) : Prop := ∀ y, |y| ≤ 2 → |b.boost y| ≤ b.scale

theorem shore_wide (hs : 0 < b.scale) (hm : b.Modest) (he : |e| ≤ 8) :
    b.Shore e ⊆ b.Wide e := by
  intro z h
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, h.2.2.2.2⟩
  have g := ((shore_iff hs he).mp h).belt (broad_ok he)
  obtain ⟨x,y⟩ := abs_le.mp (hm (z.2.1 2) (by karith [g.y]))
  obtain ⟨r,p⟩ := abs_le.mp h.2.2.2.1
  have u := (abs_le.mp he).2
  exact abs_le.mpr ⟨by karith [r, y, hs * g.crown.c_pos, hs * u, hs],
    by karith [p,x,hs*g.crown.c_le, hs*u, hs]⟩

variable {s : K}

theorem rSlot_rise (b : Booth K) (m : Bool) (z : TS K) (hs : 0 < s) :
    b.rSlot m (z.rise s) = b.rSlot m z := by
  rw [rSlot, TS.rise_pos, TS.c_rise z hs]
  rfl

theorem pSlot_rise (b : Booth K) (z : TS K) (hs : 0 < s) :
    b.pSlot (z.rise s) = b.pSlot z := by
  rw [pSlot, TS.rise_app, TS.I_rise z hs.le, mul_left_comm b.scale, mul_div_mul_left _ _ hs.ne']
  rfl

@[simp] theorem rSlot_foot (b : Booth K) (z : TS K) : b.rSlot false z.foot = 0 := by
  change (3-3)/b.scale = 0
  rw [sub_self, zero_div]

@[simp] theorem pSlot_foot (b : Booth K) (z : TS K) : b.pSlot z.foot = 0 := zero_div _

end Booth

namespace Caliper

variable {w : Caliper} {b : Booth K} {m : Bool} {z : TS K} {s : K}

theorem Fits.rise (h : w.Fits b m z) (hs : 0 < s) (hp : ExactPrice 0 s)
    (hw : -(z.rise s).2.2 0 ∈ Set.Icc w.bot w.top) : w.Fits b m (z.rise s) := by
  refine ⟨h.crown.rise hs hp, hw.1, hw.2, ?_, ?_, ?_⟩
  · rw [TS.c_rise z hs]; exact h.c
  · rw [Booth.rSlot_rise b m z hs]; exact h.r
  · rw [Booth.pSlot_rise b z hs]; exact h.p

theorem Fits.west (h : w.Fits b m z) (ok : w.Ok) : w.Fits b m z.west := by
  refine h.rise (inv_pos.mpr (neg_pos.mpr h.crown.west))
    (by simpa only [neg_zero] using h.crown.unit.neg.inv) ?_
  change -z.west.2.2 0 ∈ _
  rw [TS.west_eq h.crown.west.ne, neg_neg]
  exact ⟨ok.bot_hi, ok.top_lo⟩

theorem Fits.foot (h : w.Fits b false z) : w.Fits b false z.foot := by
  refine ⟨h.crown.foot, h.lo, h.hi, h.c, ?_, ?_⟩
  · rw [Booth.rSlot_foot, abs_zero]
    exact (abs_nonneg _).trans h.r
  · rw [Booth.pSlot_foot, abs_zero]
    exact (abs_nonneg _).trans h.p

theorem Fits.shift (h : w.Fits b m z) {z' : TS K}
    (hp : z'.2.2 = z.2.2) (hy : z'.2.1 2 = z.2.1 2) (hr : z'.2.1 1 = z.2.1 1) :
    w.Fits b m z' := by
  have i : z'.I = z.I := by rw [TS.I, hp, hy]; rfl
  have c : z'.c = z.c := by rw [TS.c, hp, i]; rfl
  have r : b.rSlot m z' = b.rSlot m z := by rw [Booth.rSlot, c, hy, hr]; rfl
  have p : b.pSlot z' = b.pSlot z := by rw [Booth.pSlot, hp, i]; rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hy]; exact h.crown.lat
  · rw [hp]; exact h.crown.west
  · rw [hp]; exact h.crown.unit
  · rw [c]; exact h.crown.c_low
  · rw [hp]; exact h.lo
  · rw [hp]; exact h.hi
  · rw [c]; exact h.c
  · rw [r]; exact h.r
  · rw [p]; exact h.p

theorem Fits.pr (h : w.Fits b m z) (ok : w.Ok) (hs : 0 < b.scale) :
    |z.2.2 1| ≤ 0.6 * b.scale := by
  have g := h.belt ok
  have p := (Booth.pSlot_le hs h.crown.I_pos _).mp (h.p.trans ok.p_hi)
  karith [p, hs * g.I_hi]

theorem Fits.radius (h : w.Fits b m z) (ok : w.Ok) (hs : 0 < b.scale)
    {d : K} (hd : 0 ≤ d) (hm : m = true → |b.boost (z.2.1 2)| ≤ d) :
    |z.2.1 1 - 3| ≤ 5 * b.scale + d := by
  have p := (Booth.rSlot_le hs m z _).mp (h.r.trans ok.r_hi)
  cases m
  · exact le_trans p (by karith [hs, hd])
  · obtain ⟨l,u⟩ := abs_le.mp (hm rfl)
    obtain ⟨a,c⟩ := abs_le.mp p
    simp only [Bool.cond_true] at a c
    rw [abs_le]
    exact ⟨by karith [a, u, hs, hs * h.crown.c_pos],
      by karith [c, l, hs * h.crown.c_le]⟩

end Caliper

namespace TS

variable {z : TS K}

/-- Regular sector for elementary Hamiltonian calculus. -/
structure Well (z : TS K) : Prop where
  crown : z.Crown
  r : Price 0 (z.2.1 1)
  pr : Price 0 (z.2.2 1)

/-- An ordinary compact window up to time and longitude translations. -/
structure Box (z : TS K) : Prop where
  belt : z.Belt
  r : z.2.1 1 ∈ Set.Icc 2 4
  pr : |z.2.2 1| ≤ 1

theorem Box.well (h : z.Box) : z.Well :=
  ⟨h.belt.crown, (Price.ofNat 4).of_le (by karith [h.r.1]) h.r.2,
    Price.one.of_abs_le (h.pr.trans (le_abs_self _))⟩

theorem Box.mom (h : z.Box) : ∀ i, |z.2.2 i| ≤ 60 :=
  three (by karith [h.belt.west_abs]) (by karith [h.pr]) h.belt.py

theorem Box.foot (h : z.Box) : z.foot.Box := by
  have g := h.belt
  refine ⟨⟨g.lat, g.west_lo, g.west_hi, g.c_lo⟩, ?_, ?_⟩
  · exact show (3:K) ∈ Set.Icc 2 4 from ⟨by karith, by karith⟩
  · change |(0:K)| ≤ 1
    rw [abs_zero]
    exact zero_le_one

theorem Well.mom (h : z.Well) : Price 0 z.2.2 :=
  three h.crown.unit.price h.pr h.crown.py_price

theorem Well.near (h : z.Well) {z' : TS K} (hd : High 0 (z'-z)) : z'.Well := by
  have dr : Price 0 (z'.2.1 1 - z.2.1 1) := hd.price.snd.fst.apply 1
  have dp : Price 0 (z'.2.2 1 - z.2.2 1) := hd.price.snd.snd.apply 1
  exact ⟨h.crown.near hd,
    by simpa only [add_sub_cancel] using h.r.add dr,
    by simpa only [add_sub_cancel] using h.pr.add dp⟩

theorem Well.foot (h : z.Well) : z.foot.Well :=
  ⟨h.crown.foot, Price.ofNat 3, Price.zero⟩

theorem Well.rise (h : z.Well) {s : K} (hs : 0 < s) (hp : ExactPrice 0 s) :
    (z.rise s).Well := by
  refine ⟨h.crown.rise hs hp, h.r, ?_⟩
  rw [rise_app]
  simpa only [add_zero] using hp.price.mul h.pr

theorem Well.west (h : z.Well) : z.west.Well :=
  h.rise (inv_pos.mpr (neg_pos.mpr h.crown.west))
    (by simpa only [neg_zero] using h.crown.unit.neg.inv)

theorem Well.price_sub_foot (h : z.Well) : Price 0 (z-z.foot) := by
  refine Price.pair ?_ (Price.pair ?_ ?_)
  · change Price 0 (z.1 - z.1)
    rw [sub_self]
    exact .zero
  · apply three
    · change Price 0 (z.2.1 0 - z.2.1 0)
      rw [sub_self]
      exact .zero
    · exact h.r.sub h.foot.r
    · exact h.crown.y_price.sub h.crown.y_price
  · exact h.mom.sub h.foot.mom

end TS

theorem Caliper.Fits.box {w : Caliper} {b : Booth K} {m : Bool} {z : TS K}
    (h : w.Fits b m z) (ok : w.Ok) (hs : 0 < b.scale) (hs' : b.scale ≤ 0.001)
    (hm : m = true → |b.boost (z.2.1 2)| ≤ 0.1) : z.Box := by
  obtain ⟨x,y⟩ := abs_le.mp (h.radius ok hs (by karith) hm)
  exact ⟨h.belt ok, ⟨by karith [x,hs'], by karith [y,hs']⟩,
    by karith [h.pr ok hs, hs']⟩

/-! ## Homogeneity

Elementary facts on the homogeneous extension and on the residual.
-/

open Filter
open scoped Matrix

variable {s : K} {z : TS K} {f g : TS K → K}

theorem rehom_eq (f : TS K → K) (z : TS K) :
    rehom f z = -z.2.2 0 * f z.west := rfl

theorem rehom_rise (f : TS K → K) (z : TS K) (hs : s ≠ 0) :
    rehom f (z.rise s) = s * rehom f z := by
  rw [rehom_eq, TS.rise_app, TS.west_rise z hs, rehom_eq, ← mul_neg, mul_assoc]

theorem lofted_rehom (f : TS K → K) (S : Set (TS K)) : Lofted S (rehom f) :=
  fun z _ _ hs _ => rehom_rise f z hs.ne'

theorem TS.rise_add (x y : TS K) (s : K) :
    (x+y).rise s = x.rise s + y.rise s :=
  Prod.ext rfl (Prod.ext rfl (smul_add _ _ _))

theorem TS.rise_sub (x y : TS K) (s : K) :
    (x-y).rise s = x.rise s - y.rise s :=
  Prod.ext rfl (Prod.ext rfl (smul_sub _ _ _))

theorem TS.rise_smul (x : TS K) (s t : K) :
    (t • x).rise s = t • x.rise s :=
  Prod.ext rfl (Prod.ext rfl (smul_comm s t _))

theorem difZ_times {X : Type} [Add X] [SMul K X]
    (f : X → K) (x v : X) (s : K) :
    difZ (fun y => s*f y) x v = s * difZ f x v := by
  by_cases hs : s = 0
  · subst s
    simp only [zero_mul, difZ_const]
  by_cases h : ∃ a, HasDifZ f x v a
  · exact ((hasDifZ_of_exists h).const_smul s).difZ
  have h' : ¬ ∃ a, HasDifZ (fun y => s*f y) x v a := by
    rintro ⟨a,hg⟩
    have p := hg.const_smul s⁻¹
    simp only [smul_eq_mul, inv_mul_cancel_left₀ hs] at p
    exact h ⟨_,p⟩
  rw [difZ, dite_eq_right h', difZ, dite_eq_right h]

theorem difZ_rise
    (e : ∀ᶠ y : TS K in nhdsZ z, g (y.rise s) = s*f y) (v : TS K) :
    difZ g (z.rise s) (v.rise s) = s * difZ f z v := by
  rw [← difZ_times]
  apply difZ_congr_line
  filter_upwards [(limZ_line z v).tendsto.eventually e] with t ht
  rw [← TS.rise_smul, ← TS.rise_add, ht]

theorem clean_rise (f : TS K → K) (z : TS K) (hs : s ≠ 0) :
    clean f (z.rise s) = s * clean f z := by
  unfold clean
  simp only [TS.foot_rise, rehom_rise f _ hs, ← TS.rise_sub]
  rw [difZ_rise (Eventually.of_forall (fun y => rehom_rise f y hs)), mul_sub, mul_sub]

theorem lofted_clean (f : TS K → K) (S : Set (TS K)) : Lofted S (clean f) :=
  fun z _ _ hs _ => clean_rise f z hs.ne'

theorem clean_foot (f : TS K → K) (z : TS K) : clean f z.foot = 0 := by
  simp only [clean, TS.foot_foot, sub_self, difZ_dir_zero]

theorem gradTS_rise (hs : s ≠ 0)
    (hg : ∀ v, HasDifZ g (z.rise s) v (difZ g (z.rise s) v))
    (e : ∀ᶠ y : TS K in nhdsZ z, g (y.rise s) = s*f y) :
    gradTS g (z.rise s) =
      (s * (gradTS f z).1, s • (gradTS f z).2.1, (gradTS f z).2.2) := by
  have X (a : K) (b : KV 3) :
      difZ g (z.rise s) (a,b,0) = s * difZ f z (a,b,0) := by
    have p : TS.rise (a,b,0) s = (a,b,0) :=
      Prod.ext rfl (Prod.ext rfl (smul_zero _))
    have d := difZ_rise e (a,b,0)
    rw [p] at d
    exact d
  have P (p : KV 3) :
      difZ g (z.rise s) (0,0,p) = difZ f z (0,0,p) := by
    have a : TS.rise (0,0,p) s = s • ((0,0,p) : TS K) :=
      Prod.ext (smul_zero s).symm (Prod.ext (smul_zero s).symm rfl)
    have d := difZ_rise e (0,0,p)
    rw [a, ((hg _).dir_smul s).difZ] at d
    exact mul_left_cancel₀ hs d
  exact Prod.ext (X 1 0) (Prod.ext
    (funext (fun i => X 0 (Pi.single i 1)))
    (funext (fun i => P (Pi.single i 1))))

theorem castTo_rise (hs : s ≠ 0)
    (hg : ∀ v, HasDifZ g (z.rise s) v (difZ g (z.rise s) v))
    (e : ∀ᶠ y : TS K in nhdsZ z, g (y.rise s) = s*f y) :
    (z.rise s).castTo g = (z.castTo f).rise s := by
  rw [TS.castTo, gradTS_rise hs hg e]
  rfl

@[simp] theorem Ticks.seat_rise (b : Ticks K) (z : TS K) (s : K) :
    b.seat (z.rise s) = b.seat z := rfl

theorem root_rise (g : KMat 4 4) (p : KV 3) (hs : 0 ≤ s) :
    OpticK.root g (s • p) = s * OpticK.root g p := by
  have k : ktx 0 (s • p) = s • ktx 0 p := by
    apply funext
    intro i
    fin_cases i
    · exact (mul_zero s).symm
    all_goals rfl
  unfold OpticK.root
  simp only [k, Matrix.mulVec_smul, Pi.smul_apply, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  have a (x y z : K) :
      (s*x)^2 - y*(s*(s*z)) = s^2 * (x^2-y*z) := by karith
  rw [a, K.sqrt_mul (sq_nonneg _), K.sqrt_sq hs, ← mul_sub, mul_div_assoc]

namespace Booth

variable (b : Booth K) (metric : KV 4 → KMat 4 4)

theorem target_rise {Q : TS K → K} (hs : 0 < s)
    (h : Q (z.rise s) = s * Q z) :
    b.target Q (z.rise s) = s * b.target Q z := by
  rw [target, TS.I_rise z hs.le, TS.c_rise z hs, TS.rise_fst, h,
    mul_assoc, ← mul_add]
  rfl

/-- Covariance under rescaling the momentum and pulling back the generator.
This assumes `g` at the scaled point equals s times `f` at the unscaled
point, also in a neighborhood. Q is assumed homogeneous. -/
theorem pkl_rise {Q : TS K → K} (hs : 0 < s)
    (hg : ∀ v, HasDifZ g (z.rise s) v (difZ g (z.rise s) v))
    (e : ∀ᶠ y : TS K in nhdsZ z, g (y.rise s) = s*f y)
    (hq : ∀ y : TS K, Q (y.rise s) = s * Q y) :
    b.pkl metric g Q (z.rise s) = s * b.pkl metric f Q z := by
  unfold pkl
  rw [gradTS_rise hs.ne' hg e]
  have a := b.target_rise hs (hq (z.castTo f))
  let root := OpticK.root (metric z.loc)
  change (root (s • z.2.2 + s • (gradTS f z).2.1) + s * (gradTS f z).1
    - b.target Q ((z.castTo f).rise s)) = _
  rw [a, ← smul_add, show ∀ p : KV 3, root (s • p) = s * root p from
    fun p => root_rise _ p hs.le, ← mul_add, ← mul_sub]
  rfl

/-- Homogeneity of KL for variables obtained by homogeneous extension. -/
theorem lofted_pkl (F Q : TS K → K) {S : Set (TS K)}
    (hf : ∀ z ∈ S, ∀ v, HasDifZ (rehom F) z v (difZ (rehom F) z v)) :
    Lofted S (b.pkl metric (rehom F) (clean Q)) :=
  fun _ _ _ hs h => b.pkl_rise metric hs (hf _ h)
    (Eventually.of_forall (fun y => rehom_rise F y hs.ne')) (fun y => clean_rise Q y hs.ne')

end Booth

/-! ## Time and longitude translations -/

namespace TS

structure Drift (d : TS K) : Prop where
  r : d.2.1 1 = 0
  y : d.2.1 2 = 0
  p : d.2.2 = 0

def slide (t a : K) : TS K :=
  (t, vec3 a 0 0, 0)

theorem slide_drift (t a : K) : (slide t a).Drift :=
  ⟨rfl,rfl,rfl⟩

namespace Drift

variable {d : TS K} (h : d.Drift)
include h

theorem eq_slide : d = slide d.1 (d.2.1 0) :=
  Prod.ext rfl (Prod.ext (funext (three rfl h.r h.y)) h.p)

theorem neg : (-d).Drift :=
  ⟨show -d.2.1 1 = 0 from neg_eq_zero.mpr h.r,
    show -d.2.1 2 = 0 from neg_eq_zero.mpr h.y,
    show -d.2.2 = 0 from neg_eq_zero.mpr h.p⟩

theorem add_r (z : TS K) : (z+d).2.1 1 = z.2.1 1 :=
  show z.2.1 1 + d.2.1 1 = _ by rw [h.r, add_zero]
theorem add_y (z : TS K) : (z+d).2.1 2 = z.2.1 2 :=
  show z.2.1 2 + d.2.1 2 = _ by rw [h.y, add_zero]
theorem add_p (z : TS K) : (z+d).2.2 = z.2.2 :=
  show z.2.2 + d.2.2 = _ by rw [h.p, add_zero]

theorem I_add (z : TS K) : TS.I (z+d) = z.I := by
  rw [TS.I, h.add_p, h.add_y]; rfl

theorem c_add (z : TS K) : TS.c (z+d) = z.c := by
  rw [TS.c, h.add_p, h.I_add]; rfl

theorem crown_add (hz : z.Crown) : TS.Crown (z+d) := by
  constructor
  · rw [h.add_y]; exact hz.lat
  · rw [h.add_p]; exact hz.west
  · rw [h.add_p]; exact hz.unit
  · rw [h.c_add]; exact hz.c_low

theorem fits_add {w : Caliper} {b : Booth K} {m : Bool}
    (hz : w.Fits b m z) : w.Fits b m (z+d) :=
  hz.shift (h.add_p z) (h.add_y z) (h.add_r z)

theorem foot_add (z : TS K) : TS.foot (z+d) = z.foot + d := by
  refine Prod.ext rfl (Prod.ext (funext (three rfl ?_ rfl)) ?_)
  · rw [h.add_r]
    rfl
  · rw [h.add_p, TS.foot, h.add_p]
    rfl

theorem rise_add (z : TS K) (s : K) : TS.rise (z+d) s = z.rise s + d := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  rw [h.add_p, rise_mom, h.add_p]
  rfl

theorem west_add (z : TS K) : TS.west (z+d) = z.west + d := by
  rw [TS.west, h.add_p, h.rise_add]
  rfl

end Drift
end TS

variable {d : TS K}

theorem difZ_shift (e : ∀ᶠ y in nhdsZ z, g (y+d) = f y) (v : TS K) :
    difZ g (z+d) v = difZ f z v := by
  apply difZ_congr_line
  filter_upwards [(limZ_line z v).tendsto.eventually e] with t ht
  rw [add_right_comm _ d]
  exact ht

theorem gradTS_shift (e : ∀ᶠ y in nhdsZ z, g (y+d) = f y) :
    gradTS g (z+d) = gradTS f z :=
  Prod.ext (difZ_shift e _) (Prod.ext
    (funext (fun _ => difZ_shift e _))
    (funext (fun _ => difZ_shift e _)))

theorem castTo_shift (e : ∀ᶠ y in nhdsZ z, g (y+d) = f y) :
    TS.castTo g (z+d) = z.castTo f + d := by
  rw [TS.castTo, gradTS_shift e]
  exact Prod.ext rfl (Prod.ext (add_right_comm _ _ _) rfl)

theorem rehom_shift (h : d.Drift) (e : ∀ y, g (y+d) = f y) (z : TS K) :
    rehom g (z+d) = rehom f z := by
  rw [rehom_eq, h.add_p, h.west_add, e]
  rfl

theorem clean_shift (h : d.Drift) (e : ∀ y, g (y+d) = f y) (z : TS K) :
    clean g (z+d) = clean f z := by
  unfold clean
  simp only [h.foot_add, add_sub_add_right_eq_sub, rehom_shift h e]
  rw [difZ_shift (Eventually.of_forall (rehom_shift h e))]

namespace Booth

variable (b : Booth K)

theorem pkl_eq (g : KV 4 → KMat 4 4) (A Q : TS K → K) (z : TS K) :
    b.pkl g A Q z =
    OpticK.root (g z.loc) (z.2.2 + (gradTS A z).2.1) +
    (gradTS A z).1 - b.target Q (z.castTo A) := rfl

/-- Covariance under translating time and longitude. -/
theorem pkl_shift {g g' : KV 4 → KMat 4 4} {A Q A' Q' : TS K → K}
    (h : d.Drift)
    (hf : ∀ t c, b.freq (t+d.1,c) = b.freq (t,c))
    (hg : g' (TS.loc (z+d)) = g z.loc)
    (ha : ∀ᶠ y in nhdsZ z, A' (y+d) = A y)
    (hq : ∀ y, Q' (y+d) = Q y) :
    b.pkl g' A' Q' (z+d) = b.pkl g A Q z := by
  rw [pkl_eq, pkl_eq, gradTS_shift ha, castTo_shift ha, h.add_p, hg, target,
    h.I_add, h.c_add, Prod.fst_add, hf, hq]
  rfl

end Booth

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
