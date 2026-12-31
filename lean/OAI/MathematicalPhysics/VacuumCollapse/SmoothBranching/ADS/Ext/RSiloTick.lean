module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloDaylight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Calendar arithmetic: time ticks

* `Slip.Timing` gives single-year conclusions, for use e.g. with the
  junction argument. See `Calendar.timing`.
* Further calendar conclusions involve world quantities or the move
  to the next year; see end of file. In particular, we include period
  refinement for the raw calendar.

Construction recap:

* Two dyadic grids with common base. First is for relatively low-cost
  angular derivatives and resonance testing. Second, costing much more,
  allows fine rounding.
* Possible even slower angle on top of this (one year only); before
  specializing to a common time variable, use the angle variation.
* Merge and inherit. There can also be a multiple of the long period
  needed starting in the second year.
* Refinement: see specification `Spacing.Train`. In particular via
  `Round` this gives exact inheritance of periods, including at
  specialization to a common time variable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open Ultra ZoomCalc Stage Desk

/-! ## Mesh specifications -/

/-- Angular lattice frequencies. Each faster mesh is contained in
the next slower one. `whole` tests integrality. -/
structure Spacing.Train {R : Type} [Field R] [LT R]
    (whole : R → Prop) (t : Spacing R) : Prop where
  whole_mul {x y} : whole x → whole y → whole (x*y)
  inherited_pos : 0 < t.inherited
  coarse_pos : 0 < t.coarse
  fine_pos : 0 < t.fine
  merged_pos : 0 < t.merged
  inherited_int : whole t.inherited⁻¹
  coarse_div : whole (t.inherited / t.coarse)
  fine_div : whole (t.coarse / t.fine)
  merged_div : whole (t.fine / t.merged)
  slow_div : whole (t.slow / t.merged)

/-- Real mesh. -/
abbrev Spacing.Whole (x : ℝ) : Prop := ∃ n : ℤ, x = n

section
variable [Request] [Design] [Forecast] [Zoom]

namespace Slip

abbrev coarseFee (a : Slip) : ℝ := a.f * (2000 / (a.page.v 232.4 : ℝ))
abbrev fineFee (a : Slip) : ℝ := a.f * (3 * (a.page.v 232.2 : ℝ))

/-- Single-year timing specification. Read positive frequencies,
e.g. `coarse` is much smaller than `inherited`, `fine` much smaller
than `coarse`. -/
structure Timing (l : Lane) (a : Slip) : Prop extends Spacing.Train IntK a.time where
  inherited_first : a.age = 0 → a.time.inherited = 1
  inherited_price : Price 0 a.time.inherited
  inherited_low : Low (a.x * a.page.v 235.5) a.time.inherited
  coarse_exact : ExactPrice a.coarseFee a.time.coarse
  fine_exact : ExactPrice a.fineFee a.time.fine
  merged_price : Price a.fineFee a.time.merged
  merged_low : Low (a.f * a.page.v 235.5) a.time.merged
  merged_eq : ¬ (l = .main ∧ a.age = 0) → a.time.merged = a.time.fine
  slow_nonneg : 0 ≤ a.time.slow
  slow_price : Price (a.f * a.page.v 234.8) a.time.slow
  slow_low : (l = .main ∧ a.age = 0) → Low (a.f * a.page.v 235.5) a.time.slow
  slow_zero : ¬ (l = .main ∧ a.age = 0) → a.time.slow = 0

end Slip
end

namespace Round

variable [Zoom]

/-- Reduce both arguments to centered periods. -/
theorem reduce {f : K} (hf : 0 < f) (μ v t : K) :
    ∃ v' t', Round f μ (v-v') (t-t') ∧ |v'| ≤ K.pi ∧ |t'| ≤ K.pi / f := by
  have hp : (0 : K) < 2*K.pi := mul_pos (by norm_num) K.pi_pos
  have step (x : K) : ∃ y : K, |y| ≤ K.pi ∧ IntK ((x-y)/(2*K.pi)) := by
    obtain ⟨n, i, l, u⟩ := IntK.exists_floor ((x+K.pi) / (2*K.pi))
    rw [le_div_iff₀ hp] at l
    rw [div_lt_iff₀ hp] at u
    refine ⟨x - n * (2*K.pi), abs_le.mpr ⟨?_, ?_⟩, ?_⟩
    · linarith only [l]
    · linarith only [u]
    rw [sub_sub_cancel, mul_div_cancel_right₀ _ hp.ne']
    exact i
  obtain ⟨z, zl, zi⟩ := step (f*t)
  obtain ⟨y, yl, yi⟩ := step (v + μ*(t-z/f))
  refine ⟨y, z/f, ⟨?_, ?_⟩, yl, ?_⟩
  · rw [mul_sub, mul_div_cancel₀ _ hf.ne']
    exact zi
  · rwa [sub_add_eq_add_sub]
  · rw [abs_div, abs_of_pos hf]
    exact div_le_div_of_nonneg_right zl hf.le

end Round

namespace Spacing.Whole

theorem zero : Whole 0 := ⟨0, by simp⟩
theorem one : Whole 1 := ⟨1, by simp⟩

theorem mul {x y : ℝ} (hx : Whole x) (hy : Whole y) : Whole (x*y) :=
  let ⟨i, a⟩ := hx; let ⟨j, b⟩ := hy
  ⟨i*j, by rw [a,b,Int.cast_mul]⟩

theorem bin (n : ℕ) : Whole (2^n) := ⟨2^n, by simp⟩

theorem transfer [Zoom] {a : K} {x : Hy ℝ} (r : Reads a x) (h : Ev (Whole x)) :
    IntK a := by
  refine ⟨⌊x⌋, r.congr (h.mono ?_)⟩
  rintro u ⟨n, e⟩
  change x = (⌊x⌋ : ℝ)
  rw [e, Int.floor_intCast]

end Spacing.Whole

/-! ## Real grid construction -/

namespace Almanac
open Spacing

theorem refined_lt {b y : ℝ} (p : 0 < b) (h : b ≤ y) :
    y ≤ refined b y ∧ refined b y < y*2 := by
  have q := p.trans_le h
  have a := Real.log_nonneg ((one_le_div p).mpr h)
  have t : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold refined
  constructor
  · rw [mul_comm, ← div_le_iff₀ p]
    rw [← Real.log_le_log_iff (div_pos q p) (pow_pos (by norm_num) _), Real.log_pow,
      ← div_le_iff₀ t]
    exact Nat.le_ceil _
  · rw [mul_comm b, ← lt_div_iff₀ p, mul_div_right_comm]
    rw [← Real.log_lt_log_iff (pow_pos (by norm_num) _) (mul_pos (div_pos q p) (by norm_num)),
      Real.log_pow, Real.log_mul (div_pos q p).ne' (by norm_num), ← lt_div_iff₀ t, add_div,
      div_self t.ne']
    exact Nat.ceil_lt_add_one (div_nonneg a t.le)

@[expose] def Dyad (b x : ℝ) : Prop := ∃ n : ℕ, x = (b * 2^n)⁻¹

namespace Dyad

variable {b x y : ℝ}

theorem pos (h : Dyad b x) (p : 0 < b) : 0 < x :=
  let ⟨_, hx⟩ := h
  hx.symm ▸ inv_pos.mpr (mul_pos p (pow_pos (by norm_num) _))

theorem int (h : Dyad b x) (i : Whole b) : Whole x⁻¹ := by
  obtain ⟨_, rfl⟩ := h
  rw [inv_inv]
  exact i.mul (Whole.bin _)

theorem div (h : Dyad b x) (k : Dyad b y) (p : 0 < b) (le : y ≤ x) :
    Whole (x / y) := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨n, rfl⟩ := k
  have p2 : (0:ℝ) < 2 := by norm_num
  rw [inv_le_inv₀ (by positivity) (by positivity), mul_le_mul_iff_right₀ p,
    pow_le_pow_iff_right₀ (by norm_num)] at le
  rw [inv_div_inv, mul_div_mul_left _ _ p.ne', div_eq_mul_inv, ← pow_sub₀ _ p2.ne' le]
  exact Whole.bin _

end Dyad

variable [Request] [Design] [Block] [Bell] [AlmanacTables] [UIdx]

theorem base_pos (l : Lane) (i : ℤ) : 0 < base l i :=
  zero_lt_one.trans_le (base_ge ..)

theorem base_int (l : Lane) (i : ℤ) : Whole (base l i) := by
  unfold base
  split
  · exact Whole.mul Bell.int AlmanacTables.int
  · exact Whole.one

variable [Forecast] (l : Lane) (z : Mark)

theorem fine_dyad : Dyad (base l z.i) (fine l z) := ⟨_, rfl⟩
theorem coarse_dyad : Dyad (base l z.i) (coarse l z) := ⟨_, rfl⟩

theorem inherited_dyad : Dyad (base l z.i) (inherited l z) := by
  dsimp only [inherited]
  split
  · rename_i h
    rw [base, ite_eq_right (fun a => h.not_gt a.2)]
    exact ⟨0, by simp⟩
  rename_i h
  unfold merged
  split
  · rename_i h1
    have hz : l = .main ∧ (z.shift (-1)).i = 0 :=
      ⟨h1.1, by dsimp [Mark.shift]; omega⟩
    obtain ⟨n, hn⟩ := fine_dyad l (z.shift (-1))
    rw [base, ite_eq_right (fun a => a.2.ne hz.2.symm), one_mul] at hn
    rw [ite_eq_left hz, hn]
    rw [base, ite_eq_left (And.intro h1.1 (lt_of_not_ge h))]
    exact ⟨n, by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, mul_inv_rev]; ring⟩
  · rename_i h1
    have a (hl : l = .main) : 0 < (z.shift (-1)).i := by
      have : z.i ≠ 1 := fun e => h1 ⟨hl,e⟩
      dsimp [Mark.shift]; omega
    have hb : base l z.i = base l (z.shift (-1)).i := by
      unfold base
      by_cases hl : l = .main
      · rw [ite_eq_left (And.intro hl (lt_of_not_ge h)), ite_eq_left (And.intro hl (a hl))]
      · rw [ite_eq_right (fun g => hl g.1), ite_eq_right (fun g => hl g.1)]
    rw [hb, ite_eq_right (fun g => (a g.1).ne' g.2)]
    exact fine_dyad ..

theorem fine_pos : 0 < fine l z := (fine_dyad ..).pos (base_pos ..)

theorem merged_pos : 0 < merged l z := by
  unfold merged
  split
  · exact div_pos (fine_pos ..) (zero_lt_one.trans_le Bell.den_bounds.1)
  · exact fine_pos ..

theorem train (hc : coarse l z ≤ inherited l z) (hf : fine l z ≤ coarse l z) :
    Train Whole (spacings l z) := by
  have p := base_pos l z.i
  have a := inherited_dyad l z
  have b := coarse_dyad l z
  have d := fine_dyad l z
  refine ⟨Whole.mul, a.pos p, b.pos p, d.pos p, merged_pos .., a.int (base_int ..),
    a.div b p hc, b.div d p hf, ?_, ?_⟩
  · change Whole (fine l z / merged l z)
    unfold merged
    split
    · rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (fine_pos ..).ne']
      exact Bell.int
    · rw [div_self (fine_pos ..).ne']
      exact Whole.one
  · dsimp only [spacings, merged]
    split
    · rw [div_div_eq_mul_div, div_eq_mul_inv]
      exact Whole.mul Bell.int_mul (d.int (base_int ..))
    · rw [zero_div]; exact Whole.zero

/-- Inheritance formula. -/
theorem carry (h : 0 ≤ z.i) :
    inherited l z.next =
      if l = .main ∧ z.i = 0 then merged l z / AlmanacTables.multiple
      else merged l z := by
  have e : z.next.shift (-1) = z := by
    rw [Mark.next, ← Mark.shift_add, add_neg_cancel, Mark.shift_zero]
  dsimp only [inherited]
  rw [e]
  have e' : z.next.i = z.i+1 := rfl
  rw [e', ite_eq_right (by omega)]
  simp only [add_eq_right]

theorem roll (h : 0 ≤ z.i) : Whole (merged l z / inherited l z.next) := by
  rw [carry _ _ h]
  split
  · rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (merged_pos ..).ne']
    exact AlmanacTables.int
  · rw [div_self (merged_pos ..).ne']
    exact Whole.one

theorem harbor (h : 0 < z.i) :
    Whole (Bell.slow / AlmanacTables.multiple / inherited .main z) := by
  obtain ⟨n,e⟩ := inherited_dyad .main z
  rw [e, base, ite_eq_left (And.intro rfl h), div_inv_eq_mul]
  have p := zero_lt_one.trans_le AlmanacTables.multiple_bounds.1
  rw [← mul_assoc, mul_comm Bell.den, ← mul_assoc, div_mul_cancel₀ _ p.ne']
  exact Whole.mul Bell.int_mul (Whole.bin _)

end Almanac

namespace Calendar

variable [Request] [Design] [Forecast] [Block] [Zoom] [Desk] [Calendar] [Bell] [AlmanacTables]

variable {i : ℤ}

theorem Run.first (hi : Run i) : Ev ((here.shift i).i = 0 ↔ (slip i).age = 0) := by
  filter_upwards [hi, age_eq i] with u h e
  rw [Fin.ext_iff]
  change here.i + i = 0 ↔ _ = 0
  omega

theorem bell_first (hi : Run i) :
    Ev ((lane = .main ∧ (here.shift i).i = 0) ↔ (lane = .main ∧ (slip i).age = 0)) :=
  hi.first.mono (fun e => and_congr_right (fun _ => e))

theorem year_slow (hi : Run i) :
    (slip i).time.slow =
      if lane = .main ∧ (slip i).age = 0 then slow else 0 := by
  apply (link i).time.slow.uniq
  split
  · rename_i h
    exact read_slow.congr ((bell_first hi).mono (fun e => (ite_eq_left (e.mpr h)).symm))
  · rename_i h
    exact Reads.zero.congr ((bell_first hi).mono (fun e => (ite_eq_right (mt e.mp h)).symm))

theorem merged_eq (hi : Run i) :
    (slip i).time.merged =
      if lane = .main ∧ (slip i).age = 0 then (slip i).time.fine / den
      else (slip i).time.fine := by
  apply (link i).time.merged.uniq
  split
  · rename_i h
    exact ((link i).time.fine.div read_den tag_den.ne_zero).congr
      ((bell_first hi).mono (fun e => (ite_eq_left (e.mpr h)).symm))
  · rename_i h
    exact (link i).time.fine.congr
      ((bell_first hi).mono (fun e => (ite_eq_right (mt e.mp h)).symm))

theorem carry (hi : Run i) :
    (slip (i+1)).time.inherited =
      if lane = .main ∧ (slip i).age = 0 then (slip i).time.merged / multiple
      else (slip i).time.merged := by
  have e : Ev ((raw (i+1)).time.inherited =
      if lane = .main ∧ (slip i).age = 0 then (raw i).time.merged / visit AlmanacTables.multiple
      else (raw i).time.merged) := by
    filter_upwards [hi, bell_first hi] with u h f
    unfold raw
    rw [Mark.shift_add]
    simpa only [f] using! (@Almanac.carry _ _ _ _ _ world _ lane (here.shift i) h)
  apply (link _).time.inherited.uniq
  split
  · rename_i h
    exact ((link i).time.merged.div read_multiple tag_multiple.ne_zero).congr
      (e.mono (fun a => (a.trans (ite_eq_left h)).symm))
  · rename_i h
    exact (link i).time.merged.congr (e.mono (fun a => (a.trans (ite_eq_right h)).symm))

theorem inherited_first (hi : Run i) (h : (slip i).age = 0) :
    (slip i).time.inherited = 1 :=
  (link i).time.inherited.uniq (Reads.one.congr
    (hi.first.mono (fun e => (ite_eq_left (e.mpr h).le).symm)))

open Spacing

theorem roll_raw (hi : Run i) :
    Ev (Whole ((raw i).time.merged / (raw (i+1)).time.inherited)) := by
  filter_upwards [hi] with u h
  unfold raw
  rw [Mark.shift_add]
  exact @Almanac.roll _ _ _ _ _ world _ lane (here.shift i) h

theorem harbor_raw (hi : Run i) (hl : lane = .main) (ha : (slip i).age ≠ 0) :
    Ev (Whole (visit Bell.slow / visit AlmanacTables.multiple /
      (raw i).time.inherited)) := by
  filter_upwards [hi, hi.first] with u h e
  unfold raw
  rw [hl]
  exact @Almanac.harbor _ _ _ _ _ world _ (here.shift i)
    (lt_of_le_of_ne h (Ne.symm (mt e.mp ha)))

end Calendar

/-! ## Cost comparisons -/

namespace Slip

variable [Request] [Design] [Forecast] [Zoom] (a : Slip)

theorem f_pos : 0 < a.f :=
  mul_pos a.pos (Nat.cast_pos.mpr (a.page.pos (by decide)))

theorem coarseFee_pos : 0 < a.coarseFee := by eprice [a.pos]

theorem coarseFee_lb : a.x * a.page.v 235.5 < a.coarseFee := by
  eprice [a.pos]

theorem coarseFee_lt : a.coarseFee < a.fineFee := by eprice [a.pos]

theorem fineFee_pos : 0 < a.fineFee := a.coarseFee_pos.trans a.coarseFee_lt

theorem fineFee_le : a.fineFee ≤ a.f * a.page.v 235.5 := by eprice [a.pos]

end Slip

namespace Calendar

variable [Request] [Design] [Forecast] [Block] [Zoom] [Desk] [Calendar] [Bell] [AlmanacTables]
    [Compact] [Forecast.Ready]

variable {i : ℤ}

omit [Compact] in
private theorem costs_first (hi : Run i) (h : lane = .main ∧ (slip i).age = 0) :
    (slip i).f * (slip i).page.v 234.8 ≤ mw * 0.5 ∧
    mw * 2 ≤ (slip i).f * (slip i).page.v 235.5 ∧
    (slip i).fineFee - -(mw * 4) - -(mw * s 225) ≤ (slip i).f * (slip i).page.v 235.5 := by
  have he := hi.early (h.2 ▸ by decide)
  have := initial he
  have e : (slip i).page = firstMenu := Initial.all_first _
  have x : (slip i).x = Lane.main.startWt := (xw_start (hi.start h.2)).trans (by rw [h.1])
  unfold Slip.fineFee Slip.f mw
  rw [e, x, dw_early he]
  dsimp only [Lane.startWt]
  eprice []

private theorem cost_later (hi : Run i) (hl : lane = .main) (ha : (slip i).age ≠ 0) :
    -(slip i).coarseFee < -(mw * 4) + -(mw * s 225) := by
  by_cases h : Late
  · simpa only [mw, dw_late h, zero_mul, neg_zero, add_zero] using
      neg_neg_of_pos (slip i).coarseFee_pos
  have := initial h
  have yi : Ev ((1:ℕ) ≤ here.i + i) := by
    filter_upwards [hi.prev ha] with u e
    omega
  have a := xw_ge 1 yi
  rw [hl, pow_one] at a
  dsimp only [Lane.startWt] at a
  have e : (slip i).page = firstMenu := Initial.all_first _
  unfold Slip.coarseFee Slip.f mw
  rw [e]
  change _ ≤ (slip i).x at a
  rw [dw_early h] at a ⊢
  eprice [a]

/-! ## Pricing the grid spacings -/

private theorem base_lt (hi : Run i) {p : ℝ} (hp : (slip i).coarseFee ≤ p) :
    Ev (@Almanac.base _ _ _ _ _ world lane (here.shift i).i ≤ stepR (-p)) := by
  by_cases cond : lane = .main ∧ (slip i).age ≠ 0
  · have lt := (neg_le_neg hp).trans_lt (cost_later hi cond.1 cond.2)
    have lt' := (tag_den.mul tag_multiple).lt (Tag.mon (-p)) lt
    have e := (read_den.mul read_multiple).ev_lt (Reads.mon _) lt'
    filter_upwards [hi, hi.first, e] with u h a b
    have hy := lt_of_le_of_ne h (Ne.symm (mt a.mp cond.2))
    unfold Almanac.base
    rw [ite_eq_left ⟨cond.1,hy⟩]
    exact b.le
  · have lt := neg_neg_of_pos ((slip i).coarseFee_pos.trans_le hp)
    filter_upwards [hi.first, stepR_lt lt] with u a b
    unfold Almanac.base
    rw [ite_eq_right (fun h => cond ⟨h.1, mt a.mpr h.2.ne'⟩)]
    rw [stepR_eq 0, Real.rpow_zero] at b
    exact b.le

private theorem stamp_of_grid (hi : Run i) {p : ℝ} (hp : (slip i).coarseFee ≤ p)
    {x : K} (r : Reads x
      (Almanac.refined (@Almanac.base _ _ _ _ _ world lane (here.shift i).i) (stepR (-p)))⁻¹) :
    Stamp p x := by
  have t := Tag.mon (-p)
  have two : Stamp 0 (K.real 2) :=
    .of_exact (.real (by norm_num)) (by rw [map_ofNat]; norm_num)
  have s := t.mul two
  have upper : x ≤ (mon (-p))⁻¹ := by
    apply r.le ((Reads.mon _).inv t.ne_zero)
    filter_upwards [base_lt hi hp] with u a
    exact inv_anti₀ (stepR_pos _) (Almanac.refined_lt
      (@Almanac.base_pos _ _ _ _ _ world _ _) a).1
  have lower : (mon (-p) * K.real 2)⁻¹ ≤ x := by
    apply (((Reads.mon _).mul (Reads.real 2)).inv s.ne_zero).le r
    filter_upwards [base_lt hi hp] with u a
    obtain ⟨l,h⟩ := Almanac.refined_lt (@Almanac.base_pos _ _ _ _ _ world _ _) a
    exact inv_anti₀ ((stepR_pos _).trans_le l) h.le
  simpa only [add_zero, neg_neg] using! s.inv.sandwich t.inv lower upper

theorem stamp_coarse (hi : Run i) : Stamp (slip i).coarseFee (slip i).time.coarse := by
  apply stamp_of_grid hi le_rfl
  apply (link i).time.coarse.congr
  filter_upwards [F_shift i, page_shift i] with u f h
  dsimp only [raw, Almanac.make, Almanac.spacings, Almanac.coarse, Slip.coarseFee]
  rw [f, h, f_eq, stepR_eq, stepR_eq, ← Real.rpow_mul Zoom.pos.le, neg_mul]
  rfl

theorem stamp_fine (hi : Run i) : Stamp (slip i).fineFee (slip i).time.fine := by
  apply stamp_of_grid hi (slip i).coarseFee_lt.le
  apply (link i).time.fine.congr
  filter_upwards [F_shift i, page_shift i] with u f h
  dsimp only [raw, Almanac.make, Almanac.spacings, Almanac.fine, Slip.fineFee]
  rw [f, h, f_eq, stepR_eq, stepR_eq, ← Real.rpow_mul_natCast Zoom.pos.le,
    neg_mul, Nat.cast_mul, Nat.cast_ofNat]
  rfl

private theorem after (hi : Run i) :
    Tag (slip i).fineFee ((slip i).f * (slip i).page.v 235.5) (slip i).time.merged ∧
    Tag (slip i).fineFee ((slip i).f * (slip i).page.v 235.5) (slip (i+1)).time.inherited := by
  rw [carry hi, merged_eq hi]
  split
  · rename_i h
    have t := (stamp_fine hi).div tag_den
    rw [sub_zero] at t
    have top := (costs_first hi h).2.2
    have y := t.div tag_multiple
    rw [sub_zero] at y
    exact ⟨t.weaken le_rfl (le_trans (le_sub_iff_add_le.mpr
      (add_le_of_nonpos_right tag_multiple.le)) top),
      y.weaken le_rfl top⟩
  · have t := (stamp_fine hi).weaken le_rfl (slip i).fineFee_le
    exact ⟨t,t⟩

private theorem tag_inherited (hi : Run i) :
    Tag 0 ((slip i).x * (slip i).page.v 235.5) (slip i).time.inherited := by
  by_cases h : (slip i).age = 0
  · rw [inherited_first hi h]
    exact Tag.one.weaken le_rfl (mul_nonneg (slip i).pos.le (Nat.cast_nonneg _))
  have t := (after (hi.prev h)).2
  have m := menu_next (i-1)
  rw [f_eq, sub_add_cancel] at t
  rw [sub_add_cancel] at m
  exact t.weaken (slip (i-1)).fineFee_pos.le
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (m.le _)) (xw_pos _).le)

open Spacing

theorem train_raw (hi : Run i) : Ev (Train Whole (raw i).time) := by
  have a := tag_inherited hi
  have b := stamp_coarse hi
  have f := stamp_fine hi
  have r := (link i).time
  filter_upwards [r.coarse.ev_lt r.inherited (b.lt a (slip i).coarseFee_lb),
    r.fine.ev_lt r.coarse (f.lt b (slip i).coarseFee_lt)] with u hc hf
  exact @Almanac.train _ _ _ _ _ world _ _ _ hc.le hf.le

theorem train (hi : Run i) : Train IntK (slip i).time := by
  have h := train_raw hi
  have r := (link i).time
  have a := (tag_inherited hi).pos
  have b := (stamp_coarse hi).pos
  have f := (stamp_fine hi).pos
  have t := (after hi).1.pos
  exact ⟨IntK.mul,a,b,f,t,
    Whole.transfer (r.inherited.inv a.ne') (h.mono (fun g => g.inherited_int)),
    Whole.transfer (r.inherited.div r.coarse b.ne') (h.mono (fun g => g.coarse_div)),
    Whole.transfer (r.coarse.div r.fine f.ne') (h.mono (fun g => g.fine_div)),
    Whole.transfer (r.fine.div r.merged t.ne') (h.mono (fun g => g.merged_div)),
    Whole.transfer (r.slow.div r.merged t.ne') (h.mono (fun g => g.slow_div))⟩

theorem timing (hi : Run i) : (slip i).Timing lane where
  toTrain := train hi
  inherited_first := inherited_first hi
  inherited_price := (tag_inherited hi).price
  inherited_low := (tag_inherited hi).low
  coarse_exact := (stamp_coarse hi).exactPrice
  fine_exact := (stamp_fine hi).exactPrice
  merged_price := (after hi).1.price
  merged_low := (after hi).1.low
  merged_eq h := (merged_eq hi).trans (ite_eq_right h)
  slow_nonneg := by
    rw [year_slow hi]
    split
    · exact tag_slow.pos.le
    · exact le_rfl
  slow_price := by
    rw [year_slow hi]
    split
    · rename_i h
      exact tag_slow.price.mono (costs_first hi h).1
    · exact .zero
  slow_low h := by
    rw [year_slow hi, ite_eq_left h]
    exact tag_slow.low.mono (costs_first hi h).2.1
  slow_zero h := (year_slow hi).trans (ite_eq_right h)

/-- Next year's inherited spacing divides even the merged spacing. -/
theorem roll (hi : Run i) :
    IntK ((slip i).time.merged / (slip (i+1)).time.inherited) :=
  Whole.transfer ((link i).time.merged.div (link _).time.inherited
    (train hi.next).inherited_pos.ne') (roll_raw hi)

theorem harbor (hi : Run i) (hl : lane = .main) (ha : (slip i).age ≠ 0) :
    IntK (slow / multiple / (slip i).time.inherited) :=
  Whole.transfer ((read_slow.div read_multiple tag_multiple.ne_zero).div
    (link _).time.inherited (train hi).inherited_pos.ne') (harbor_raw hi hl ha)

end Calendar

theorem Dawn.timing [Request] [Design] [Forecast] [Block] [Bell] [Forecast.Ready] (l : Lane) :
    (Dawn.slip l).Timing l :=
  letI := Dawn.desk l
  letI := Dawn.calendar l
  letI := AlmanacTables.dummy
  Calendar.timing Calendar.today

/-! ## Further divisibility facts -/

namespace Spacing.Train

variable {R : Type} [Field R] [LinearOrder R]
    {w : R → Prop} {t : Spacing R} (h : Train w t)
include h

theorem trans_div {a b c : R} (p : 0 < b) (f : w (a/b)) (g : w (b/c)) :
    w (a/c) := by
  have z := h.whole_mul f g
  rwa [div_mul_div_cancel₀ p.ne'] at z

theorem carry_int {a b : R} (p : 0 < a) (f : w a⁻¹) (g : w (a/b)) : w b⁻¹ := by
  rw [← one_div] at f ⊢
  exact h.trans_div p f g

theorem coarse_int : w t.coarse⁻¹ := h.carry_int h.inherited_pos h.inherited_int h.coarse_div
theorem fine_int : w t.fine⁻¹ := h.carry_int h.coarse_pos h.coarse_int h.fine_div
theorem merged_int : w t.merged⁻¹ := h.carry_int h.fine_pos h.fine_int h.merged_div

theorem inherited_fine : w (t.inherited / t.fine) :=
  h.trans_div h.coarse_pos h.coarse_div h.fine_div

theorem coarse_merged : w (t.coarse / t.merged) :=
  h.trans_div h.fine_pos h.fine_div h.merged_div

theorem inherited_merged : w (t.inherited / t.merged) :=
  h.trans_div h.coarse_pos h.coarse_div h.coarse_merged

end Spacing.Train

namespace Calendar

variable [Request] [Design] [Forecast] [Block] [Zoom] [Desk] [Calendar] [Bell] [AlmanacTables]
    [Compact] [Forecast.Ready]

theorem next_round {i : ℤ} (hi : Run i) {t : K}
    (p : IntK ((slip (i+1)).time.inherited * t / (2*K.pi))) :
    Round (slip i).time.inherited (slip i).time.slow 0 t :=
  let tr := train hi
  .via_common (train hi.next).inherited_pos
    (tr.trans_div tr.merged_pos tr.inherited_merged (roll hi))
    (tr.trans_div tr.merged_pos tr.slow_div (roll hi)) p

end Calendar

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
