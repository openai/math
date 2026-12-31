module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Tack
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Sounding
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Donor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Moored

/-!
# Coordinating the clocks

Computing the periods in chamber variables, and picking the gap scale.
In particular this sets `AlmanacTables`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KGrow KArith
open Ultra ZoomCalc AxK
open scoped Matrix Matrix.Norms.Elementwise

open Wave (Seat)
open Screen (Beacon)
open G

section
variable [Request] [Design] [Block]

/-- Bookkeeping link for the long-period lattice. -/
class Rigged [AlmanacTables] [Outer] : Prop where
  beats : Ev (Outer.beats = AlmanacTables.multiple)

namespace DriftTime

section
variable [Keel] [Bell]

def ratio : K := standard.step / (Keel.short / Keel.size)
def yaw : K := -Keel.angle / standard.step

end

section
variable [Seat] [Bell] [Tuned] [AlmanacTables]

theorem floats : standard.Floats := standard_scale.floats

theorem slow_price : ExactPrice (s 800) standard.slow :=
  (one_mul (s 800 : ℝ)) ▸ floats.slow_cost

theorem step_price : ExactPrice (-(s 800 : ℝ)) standard.step := by
  unfold Port.step
  kgrow [slow_price]

private theorem step_seat : Price (s 800) (standard.step * Keel.size - Seat.t) := by
  have t : ExactPrice 0 Seat.t := by
    have h : Price 1 (Seat.t - K.pi) := Seat.t_price
    kgrow [h]
  have h : Price (2 * s 800) (standard.slow - Keel.size * (2 * K.pi / Seat.t)) := by
    kgrow [show |standard.slow - Keel.size * (2*K.pi/Seat.t)| ≤ Keel.size^2 from Tuned.tune]
  rw [show standard.step * Keel.size - Seat.t =
      -(standard.slow - Keel.size * (2*K.pi / Seat.t)) * Seat.t / standard.slow by
    unfold Port.step
    rw [div_mul_eq_mul_div, div_sub' floats.slow_pos.ne']
    congr 1
    rw [neg_sub, sub_mul, mul_assoc Keel.size, div_mul_cancel₀ _ t.ne_zero]
    karith]
  exact ((h.neg.mul t.price).div slow_price.low).mono (by karith)

variable [Keel] [Aurora] [Beacon] [Outer] [OuterBeforeAPI]

omit [Bell] [Tuned] [AlmanacTables] in
theorem short_price : ExactPrice 0 Keel.short := by
  have ha := (Reads.ofNat 3).le OuterBeforeAPI.short OuterBeforeAPI.short_range.left
  have hb := OuterBeforeAPI.short.le (Reads.ofNat 4) OuterBeforeAPI.short_range.right
  change (3:K) ≤ Keel.short at ha
  change Keel.short ≤ (4:K) at hb
  kgrow [ha, hb]

theorem ratio_price : Price (0.8 * s 800) (ratio - 1) := by
  have t : Price (0.8 * s 800) (standard.step * Keel.size - Keel.short) :=
    (step_seat.mono (by eprice [])).sub_trans (by rw [← neg_sub]; exact OuterBeforeAPI.seat.neg)
  rw [ratio, div_div_eq_mul_div, div_sub_one short_price.ne_zero]
  exact (t.div short_price.low).mono (by karith)

theorem ratio_pos : 0 < ratio := by kgrow [ratio_price]
theorem ratio_unit : ExactPrice 0 ratio := by kgrow [ratio_price]

omit [Aurora] [Beacon] [Outer] [OuterBeforeAPI] in
theorem step_ratio : standard.step / ratio = Keel.short / Keel.size :=
  div_div_cancel₀ floats.step_pos.ne'

theorem yaw_price : Price (s 800) yaw :=
  (OuterBeforeAPI.yaw.neg.div step_price.low).mono (by eprice [])

omit [Aurora] [Beacon] [Outer] [OuterBeforeAPI] in
theorem yaw_step : yaw * standard.step = -Keel.angle :=
  div_mul_cancel₀ _ floats.step_pos.ne'

theorem reads_ratio : Reads ratio watch.a :=
  floats.reads_step.div (OuterBeforeAPI.short.div (T.mon_reads _) (mon_pos _).ne')
    (div_ne_zero short_price.ne_zero (mon_pos _).ne')

theorem reads_yaw : Reads yaw watch.b :=
  OuterBeforeAPI.angle.neg.div floats.reads_step floats.step_pos.ne'

theorem watch_bounds : Ev (watch.a ∈ Set.Icc 0.99 1.01 ∧ |watch.b| ≤ 1) := by
  have j : |ratio - 1| < 0.01 := by kgrow [ratio_price]
  refine .and (.and ((Reads.ev_lt (readsScientific ..) reads_ratio ?_).mono le_of_lt)
    ((reads_ratio.ev_lt (readsScientific ..) ?_).mono le_of_lt))
    ((reads_yaw.abs.ev_lt Reads.one (by kgrow [yaw_price])).mono le_of_lt)
  · karith [(abs_lt.mp j).1]
  · karith [(abs_lt.mp j).2]

theorem watch_good [Morn] [Iris] [Iris.Glow] [Iris.Mass] [Moored] :
    Ev watch.Good := by
  have rd : Reads Iris.mass watch.mass :=
    Iris.Mass.reads.congr ((OuterBeforeAPI.mass.and Moored.mass).mono
      fun ⟨a, b⟩ => (a.trans b).symm)
  have u := T.mon_reads (s 510)
  filter_upwards [((reads_ratio.sub .one).abs.ev_lt u (by kgrow [ratio_price])),
    (reads_yaw.abs.ev_lt u (by kgrow [yaw_price])),
    ((rd.sub .one).abs.ev_lt ((T.hZ_reads.pow 2).mul (T.mon_reads (-(s 330 : ℝ))))
      (by kgrow [Iris.Glow.mass_price]))] with i a b c
  exact ⟨a.le, b.le, c.le⟩

theorem wrap [Rigged] :
    Ev (watch.a * Outer.period / m = period ∧
       ∃ z : ℤ, watch.b * period = z * (2 * Real.pi)) := by
  filter_upwards [Rigged.beats, OuterBeforeAPI.closes, OuterBeforeAPI.short_range] with i e c h
  have s : 0 < Bell.slow := m_pos.trans_le Tuned.bounds.1
  have t : 0 < Outer.short := lt_of_lt_of_le (by karith) h.1
  have w : 2 * Real.pi / Bell.slow ≠ 0 := (div_pos (by positivity) s).ne'
  rw [period, ← e, c.2.2.2]
  unfold watch
  dsimp only
  constructor
  · rw [div_div_eq_mul_div, mul_comm Outer.beats, ← mul_assoc, div_mul_cancel₀ _ t.ne',
      mul_right_comm, mul_div_cancel_right₀ _ m_pos.ne', mul_comm]
  obtain ⟨z, hz⟩ := c.2.2.1
  refine ⟨-z, ?_⟩
  rw [mul_left_comm, div_mul_cancel₀ _ w, mul_neg, hz, Int.cast_neg, neg_mul]
end
end DriftTime

/-! ## Picking the tables -/

open G.Tor G.Tor.Actual

/-- The splitting property we are given, at a pair of centers and a gap. -/
def Splits [Actual] (a t₀ φ₀ : K) : Prop :=
  ∀ t c φ : K, c ∈ Set.Icc 0.238 0.242 →
    ∀ z w : TS K, pact.CutAt Actual.proj t c φ z → pact.CutAt Actual.proj t c φ w →
      0 < z.2.2 2 → w.2.2 2 < 0 →
      |pact.reach Actual.proj z - pact.reach Actual.proj w| ≤ 0.9 * a ∧
      (|pact.m * (t - t₀)| ≤ mon (s 350) → |φ - φ₀| ≤ 0.01 →
        pact.reach Actual.proj z < pact.reach Actual.proj w - 0.001 * a)

class Marked [AlmanacTables] [Actual] where
  t₀ : K
  φ₀ : K
  splits : Splits standard.cutgap t₀ φ₀

namespace Tables

open Set Classical

variable [Actual] [Outer]

def Valid (N A : ℝ) [UIdx] : Prop :=
  N ∈ Icc 1 (m ^ s 225)⁻¹ ∧ (∃ z : ℤ, N = z) ∧
    A ∈ Icc (m ^ (2.2:ℝ)) (m ^ (1.7:ℝ))

omit [Actual] [Outer] in
private theorem fallback [UIdx] : Valid 1 (m ^ (2.2:ℝ)) :=
  let h : m ≤ 1 := Real.rpow_le_one d_pos.le d_lt_one.le (Nat.cast_nonneg _)
  ⟨⟨le_rfl, (one_le_inv₀ (pow_pos m_pos _)).mpr
      (pow_le_one₀ m_pos.le h)⟩,
   ⟨1, Int.cast_one.symm⟩,
   le_rfl, Real.rpow_le_rpow_of_exponent_ge m_pos h (by karith)⟩

omit [Actual] in
private theorem beats_ev [Seat] [Keel] [Aurora] [Beacon] [OuterBeforeAPI] :
    Ev (Outer.beats ∈ Icc 1 (m ^ s 225)⁻¹ ∧ ∃ z : ℤ, Outer.beats = z) := by
  have u : Ev (Outer.beats < (m ^ s 225)⁻¹) := by
    have rp : Reads (mon longPrice) ((m ^ s 225)⁻¹) :=
      (T.mon_reads _).congr (.of_forall (by
        intro
        rw [longPrice, neg_mul, Real.rpow_neg d_pos.le,
          Real.rpow_mul d_pos.le, Real.rpow_natCast _ (s 225)]
        rfl))
    exact OuterBeforeAPI.beats.ev_lt rp (by
      unfold longPrice
      kgrow [OuterBeforeAPI.frugal])
  exact (OuterBeforeAPI.closes.and u).mono fun ⟨c, h⟩ =>
    ⟨⟨one_le_two.trans c.2.1, h.le⟩, c.1⟩

omit [Actual] [Outer] in
private theorem m_rpow (t : ℝ) : Reads (mon ((s 800 : ℝ)*t)) (m ^ t) :=
  (T.mon_reads _).congr (.of_forall (Real.rpow_mul d_pos.le ..))

private theorem enact {a t₀ φ₀ : K} (hs : Splits a t₀ φ₀)
    (h : Ev (Valid Outer.beats (rep a))) :
    ∃ _ : AlmanacTables, Rigged ∧ Nonempty Marked := by
  let z : Hy (ℝ × ℝ) := if Valid Outer.beats (rep a)
    then (Outer.beats, rep a) else (1, m^(2.2:ℝ))
  have v : ∀ [UIdx], Valid z.1 z.2 := by
    intro
    unfold z
    split
    · assumption
    · exact fallback
  let tables : AlmanacTables :=
    { multiple := z.1
      gap := z.2
      multiple_bounds := v.1
      int := v.2.1
      gap_bounds := v.2.2 }
  have f : Ev ((Outer.beats, rep a) = z) :=
    h.mono fun h => (ite_eq_left h).symm
  have r : Reads a z.2 :=
    (Reads.rep a).congr (f.mono fun e => congrArg Prod.snd e)
  have e : standard.cutgap = a := r.of_eq
  exact ⟨tables, ⟨f.mono fun e => congrArg Prod.fst e⟩, ⟨t₀, φ₀, e.symm ▸ hs⟩⟩

variable [Seat] [Keel] [Aurora] [Beacon] [OuterBeforeAPI] [Orb.Chart] [Orb.Clip]

theorem exists_tables : ∃ _ : AlmanacTables, Rigged ∧ Nonempty Marked := by
  obtain ⟨a, t, φ, p, x, y, g⟩ := Orb.Clip.gap
  apply enact (show Splits a t φ from g)
  have u := (m_rpow 2.2).ev_lt (Reads.rep a) (by kgrow [y, p])
  have v := (Reads.rep a).ev_lt (m_rpow 1.7) (by kgrow [x])
  exact (beats_ev.and (u.and v)).mono fun ⟨h, l, r⟩ => ⟨h.1, h.2, l.le, r.le⟩

@[instance_reducible] def tables : AlmanacTables := exists_tables.choose

attribute [local instance] tables

theorem rigged : Rigged := exists_tables.choose_spec.1

@[instance_reducible] def marked : Marked := Classical.choice exists_tables.choose_spec.2

end Tables

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Harbor.Tables.tables
  SmoothBranching.ADS.Ext.Harbor.Tables.rigged
  SmoothBranching.ADS.Ext.Harbor.Tables.marked

end

/-! ## Centering a phase window -/

section
variable [Zoom]

theorem tau_price : ExactPrice 0 (2 * K.pi) := by kgrow []

theorem readsTau : Reads (2 * K.pi) (2 * Real.pi) :=
  .mul (.ofNat _) (.real _)

theorem add_period (x : K) {j : K} (hj : IntK j) :
    K.cos (x + j * (2 * K.pi)) = K.cos x := by
  obtain ⟨n, hn⟩ := hj
  have r := Reads.rep x
  exact (r.add (hn.mul readsTau)).cos.eq r.cos (.of_forall (Real.cos_add_int_mul_two_pi ..))

omit [Zoom] in
private theorem centered_real (x : ℝ) :
    ∃ n : ℤ, (x + n * (2*Real.pi))^2 ≤ 8 * (1 - Real.cos x) ∧
      |x + n * (2*Real.pi)| ≤ 4 := by
  obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ioc
    (mul_pos zero_lt_two Real.pi_pos) x (-Real.pi)
  rw [zsmul_eq_mul] at hn
  have h : |x + n * (2 * Real.pi)| ≤ Real.pi :=
    abs_le.mpr ⟨hn.1.le, by karith [hn.2]⟩
  refine ⟨n, ?_, h.trans Real.pi_le_four⟩
  have u := Real.cos_le_one_sub_mul_cos_sq h
  rw [Real.cos_add_int_mul_two_pi] at u
  have b : 1/8 ≤ 2 / Real.pi ^ 2 := by
    rw [le_div_iff₀ (pow_pos Real.pi_pos _)]
    karith [pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2]
  karith [u, mul_le_mul_of_nonneg_right b (sq_nonneg (x+n*(2*Real.pi)))]

theorem centered (x : K) :
    ∃ n, IntK n ∧ (x + n * (2*K.pi))^2 ≤ 8 * (1 - K.cos x) ∧ |x + n * (2*K.pi)| ≤ 4 := by
  obtain ⟨n, hn⟩ := ev_exists.mp (.of_forall (fun [_] => centered_real (rep x)))
  have m : Moderate (rep x + n * (2 * Real.pi)) :=
    (Moderate.const 4).of_bound
      (.of_abs_le (hn.mono fun h => h.2.trans (le_abs_self _)))
  have m : Moderate (fun [_] => n) := by
    refine ((m.sub (Reads.rep x).moderate).mul (Moderate.const ((2*Real.pi)⁻¹))).congr ?_
    exact .of_forall (fun [_] => by
      rw [add_sub_cancel_left, mul_inv_cancel_right₀ (by positivity : 2*Real.pi ≠ 0)])
  obtain ⟨j, hj⟩ := m.exists_value
  have r := Reads.rep x
  have y := r.add (hj.mul readsTau)
  exact ⟨j, ⟨n, hj⟩,
    (y.pow 2).le ((Reads.ofNat 8).mul (.sub .one r.cos)) hn.left,
    y.abs.le (.ofNat 4) hn.right⟩

def phase (x : K) := x + (centered x).choose * (2*K.pi)

theorem phase_small (x : K) : |phase x| ≤ 4 := (centered x).choose_spec.2.2

theorem sub_phase (x y : K) : K.cos (x - phase y) = K.cos (x - y) := by
  simpa only [phase, sub_add_eq_sub_sub, neg_mul, ← sub_eq_add_neg] using
    add_period (x-y) (centered y).choose_spec.1.neg
end

open G.Tor DriftTime

namespace Marked
variable [Request] [Design] [Block] [AlmanacTables] [Bell] [Keel] [Actual] [Marked]

/-- Pair for favorable phase windows, in the chamber:
slow time and longitude corresponding to the marked centers. -/
def focus : K × K :=
  (phase (standard.slow * (ratio * t₀)),
   phase (φ₀ + yaw * (ratio * t₀)))

def raw : Hy (ℝ × ℝ) := rep focus

theorem bound_raw : Ev (‖raw‖ ≤ 10) := by
  have a : |focus.1| ≤ 4 := phase_small _
  have b : |focus.2| ≤ 4 := phase_small _
  have r : Reads focus raw := Reads.rep focus
  have x := r.fst.abs.ev_lt (.ofNat 10) (by change _ < (10:K); karith [a])
  have y := r.snd.abs.ev_lt (.ofNat 10) (by change _ < (10:K); karith [b])
  exact (x.and y).mono fun ⟨h, k⟩ => max_le h.le k.le

variable [Seat] [Tuned] [Aurora] [Beacon] [Outer] [OuterBeforeAPI]

theorem refocus {t φ : K}
    (ht : 1 - mon (s 351) ≤ K.cos (standard.slow * t - focus.1))
    (hp : 1 - 0.00000001 ≤ K.cos (φ - focus.2)) :
    ∃ δ, standard.Time δ ∧
      |Keel.size * ((t+δ) / ratio - t₀)| ≤ mon (s 350) ∧
      ∃ j, IntK j ∧ |φ + 2*K.pi*j - yaw*(t+δ) - φ₀| ≤ 0.01 := by
  unfold focus at ht hp
  rw [sub_phase] at ht hp
  obtain ⟨n, hn, e, _⟩ := centered (standard.slow*t - standard.slow*(ratio*t₀))
  let δ := n * standard.step
  refine ⟨δ, ⟨n, hn, .inr ⟨rfl, rfl⟩⟩, ?_⟩
  have b : (standard.slow * (t+δ - ratio*t₀))^2 ≤ 8 * mon (s 351) := by
    have hs : standard.slow * standard.step = 2*K.pi :=
      mul_div_cancel₀ _ floats.slow_pos.ne'
    have hδ : standard.slow * δ = n*(2*K.pi) := by
      exact mul_left_comm .. |>.trans (by rw [hs])
    rw [mul_sub, mul_add, hδ, add_sub_right_comm]
    exact e.trans (by karith [ht])
  constructor
  · rw [div_sub' ratio_pos.ne']
    kgrow [slow_price, b, ratio_unit]
  obtain ⟨j, hj, k, _⟩ := centered (φ - (φ₀ + yaw * (ratio*t₀)))
  refine ⟨j, hj, ?_⟩
  have h : |φ - (φ₀ + yaw*(ratio*t₀)) + j * (2*K.pi)| ≤ 0.001 :=
    le_of_sq_le_sq (by rw [sq_abs]; exact k.trans (by karith [hp])) (by karith)
  have hy : |yaw * (t+δ - ratio*t₀)| ≤ 0.001 := by
    kgrow [slow_price, b, yaw_price]
  exact abs_le.mpr ⟨by karith [(abs_le.mp h).1, (abs_le.mp hy).2],
    by karith [(abs_le.mp h).2, (abs_le.mp hy).1]⟩

end Marked

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor
