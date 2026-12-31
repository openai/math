module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloDaylight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# Widths

Arithmetic of the interlaced width scales in a calendar
(cf. ADS rgeo "Width choices" and roptic).

This file gives formulas for the widths and fees, and proves their
separation (including treatment of the mild initial part and the
tidal-gap transition).
See the cuts at the end of the file, in particular `Slip.Tailored`,
`Calendar.tailored` (one year), `Calendar.interlace` (two consecutive years).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

section
open Ultra ZoomCalc Stage Desk

open Calendar

section
variable [Zoom]

/-- Exact positive fees, recorded in the slip. -/
structure Swatch.Stamps (w : Swatch K) (p : Swatch ℝ) : Prop where
  wide : Stamp p.wide w.wide
  past : Stamp p.past w.past
  narrow : Stamp p.narrow w.narrow
  deep : Stamp p.deep w.deep
  finer : Stamp p.finer w.finer
  pole : Stamp p.pole w.pole
  twin : Stamp p.twin w.twin

end

namespace Calendar

variable [Request] [Design] [Forecast] [Block] [Zoom] [Desk] [Calendar]
  [Bell] [AlmanacTables]

/-! ## Following the two width sequences -/

/-- The wide sequence. Intended for main. We include one year back,
i.e. the index hypothesis is `Run (i+1)`. -/
abbrev wide (i : ℤ) : ℝ := (slip i).fee.wide
/-- Deeper sequence. -/
abbrev deep (i : ℤ) : ℝ := (slip i).fee.deep

open Classical in
/-- Read the year by age, truncated at 31. Also available one year before the run. -/
@[expose] def yr (i : ℤ) : ℤ := if Run i then (slip i).age.val else -1

variable {i j : ℤ}

theorem yr_age (hi : Run i) : yr i = (slip i).age.val := ite_eq_left hi

theorem yr_nonneg (hi : Run i) : 0 ≤ yr i := by rw [yr_age hi]; omega

theorem yr_range (i : ℤ) : -1 ≤ yr i ∧ yr i ≤ 31 := by
  unfold yr
  split <;> omega

theorem yr_ev (hi : Run (i+1)) : Ev (yr i = min (here.i+i) 31) := by
  unfold yr
  split
  · rename_i h
    filter_upwards [h, age_eq i] with u a b using by omega
  · rename_i h
    filter_upwards [hi, ev_not.mpr h] with u a b using by omega

theorem yr_exact (hi : Run (i+1)) (h : yr i < 31) : Ev (here.i+i = yr i) := by
  filter_upwards [yr_ev hi] with u a using by omega

theorem yr_early (hi : Run (i+1)) (h : yr i < 31) : ¬ Late :=
  early_of_le _ ((yr_exact hi h).mono (fun a => a.le))

theorem yr_shift (hi : Run (i+1)) (h : i ≤ j) :
    yr j = min (yr i + (j - i)) 31 := by
  obtain ⟨u,a,b⟩ := ((yr_ev hi).and (yr_ev (i := j) (hi.mono (by omega)))).exists_point
  omega

theorem yr_next (hi : Run (i+1)) : yr (i+1) = min (yr i+1) 31 := by
  simpa using yr_shift hi (j := i+1) (by omega)

/-! ## Lagged widths -/

theorem past_ev (i : ℤ) : Ev ((raw i).width.past = (raw (i-1)).width.wide) :=
  .of_forall (by
    intro u
    dsimp only [raw, Almanac.make, Almanac.widths]
    rw [sub_eq_add_neg, Mark.shift_add]
    split <;> rfl)

theorem past_width (i : ℤ) : (slip i).width.past = (slip (i-1)).width.wide :=
  ((link i).width.past.congr (past_ev i)).uniq (link _).width.wide

theorem past_fee (i : ℤ) : (slip i).fee.past = wide (i-1) :=
  congrArg feeOf (past_width i)

theorem narrow_ev (i : ℤ) : Ev ((raw i).width.narrow = (raw (i+4)).width.wide) :=
  .of_forall (by
    intro u
    dsimp only [raw, Almanac.make, Almanac.widths]
    rw [Mark.shift_add]
    split <;> rfl)

theorem narrow_width (i : ℤ) : (slip i).width.narrow = (slip (i+4)).width.wide :=
  ((link i).width.narrow.congr (narrow_ev i)).uniq (link _).width.wide

theorem narrow_fee (i : ℤ) : (slip i).fee.narrow = wide (i+4) :=
  congrArg feeOf (narrow_width i)

theorem finer_ev (i : ℤ) : Ev ((raw i).width.finer = (raw (i+4)).width.deep) :=
  .of_forall (by
    intro u
    dsimp only [raw, Almanac.make, Almanac.widths]
    rw [Mark.shift_add]
    split <;> rfl)

theorem finer_width (i : ℤ) : (slip i).width.finer = (slip (i+4)).width.deep :=
  ((link i).width.finer.congr (finer_ev i)).uniq (link _).width.deep

theorem finer_fee (i : ℤ) : (slip i).fee.finer = deep (i+4) :=
  congrArg feeOf (finer_width i)

/-! ## Main formulas -/

variable (l : lane = .main)
include l

theorem read_wide (i : ℤ) :
    Reads (slip i).width.wide (fun [_] => @Almanac.wide _ _ _ _ _ world (here.shift i)) :=
  (link i).width.wide.congr (.of_forall (by
    intro u
    dsimp only [raw, Almanac.make]
    unfold Almanac.widths
    rw [ite_eq_left l]))

theorem read_deep (i : ℤ) :
    Reads (slip i).width.deep (fun [_] => @Almanac.deep _ _ _ _ world (here.shift i)) :=
  (link i).width.deep.congr (.of_forall (by
    intro u
    dsimp only [raw, Almanac.make]
    unfold Almanac.widths
    rw [ite_eq_left l]))

theorem wide_mild (hi : Run (i+1)) (h : yr i ≤ 18) :
    (slip i).width.wide = scale ^ s (274 + yr i) := by
  apply (read_wide l i).uniq
  apply (scale_read.pow _).congr
  filter_upwards [yr_exact hi (by omega)] with u e
  change (here.shift i).i = _ at e
  unfold Almanac.wide
  rw [e, ite_eq_left h]
  rfl

theorem wide_mass (hi : Run (i+1)) (h : yr i = 19) :
    (slip i).width.wide = mass := by
  apply (read_wide l i).uniq
  apply read_mass.congr
  filter_upwards [yr_exact hi (by omega)] with u e
  change (here.shift i).i = _ at e
  unfold Almanac.wide
  rw [e, ite_eq_right (by omega), ite_eq_left h]
  rfl

theorem wide_gap (hi : Run (i+1)) (h : yr i = 20) :
    (slip i).width.wide = gap * scale ^ s 294 := by
  apply (read_wide l i).uniq
  apply (read_gap.mul (scale_read.pow _)).congr
  filter_upwards [yr_exact hi (by omega)] with u e
  change (here.shift i).i = _ at e
  unfold Almanac.wide
  rw [e, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]
  rfl

omit l [Block] [Calendar] [Bell] [AlmanacTables] in
theorem lag_inv (i k : ℤ) :
    Reads (mon (xw (i-k))) ((here.shift i).shift (-k)).X⁻¹ := by
  have r := (Reads.mon _).congr ((X_shift (i-k)).mono (fun h => h.symm))
  rw [mon_neg] at r
  have rinv := r.inv (inv_pos.mpr (mon_pos _)).ne'
  rw [inv_inv] at rinv
  exact rinv.congr (.of_forall (by intro u; rw [← Mark.shift_add, ← sub_eq_add_neg]))

theorem wide_lag (hi : Run (i+1)) (h : 21 ≤ yr i) :
    (slip i).width.wide = mon (xw (i-19)) := by
  apply (read_wide l i).uniq
  apply (lag_inv i 19).congr
  filter_upwards [yr_ev hi] with u e
  have y : 21 ≤ (here.shift i).i := by change _ ≤ here.i+i; omega
  unfold Almanac.wide
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem deep_mild (hi : Run (i+1)) (h : yr i < 10) :
    (slip i).width.deep = scale ^ s (640 + yr i) := by
  apply (read_deep l i).uniq
  apply (scale_read.pow _).congr
  filter_upwards [yr_exact hi (by omega)] with u e
  change (here.shift i).i = _ at e
  unfold Almanac.deep
  rw [e, ite_eq_left h]
  rfl

theorem deep_lag (hi : Run (i+1)) (h : 10 ≤ yr i) :
    (slip i).width.deep = mon (xw (i-10)) := by
  apply (read_deep l i).uniq
  apply (lag_inv i 10).congr
  filter_upwards [yr_ev hi] with u e
  have y : 10 ≤ (here.shift i).i := by change _ ≤ here.i+i; omega
  unfold Almanac.deep
  rw [ite_eq_right (by omega)]

omit l in
private theorem first_ev (hi : Run i) :
    Ev ((here.shift i).i = 0 ↔ (slip i).age = 0) := by
  filter_upwards [hi, age_eq i] with u h e
  rw [Fin.ext_iff]
  change here.i+i = 0 ↔ _ = 0
  omega

theorem pole_first (hi : Run i) (h : (slip i).age = 0) :
    (slip i).width.pole = scale ^ s 299 := by
  apply (link i).width.pole.uniq
  apply (scale_read.pow _).congr
  filter_upwards [first_ev hi] with u e
  dsimp only [raw, Almanac.make, Almanac.widths]
  rw [ite_eq_left l]
  exact (ite_eq_left (e.mpr h)).symm

theorem pole_after (hi : Run i) (h : (slip i).age ≠ 0) :
    (slip i).width.pole = ((slip i).oldX ^ c 84)⁻¹ := by
  apply (link i).width.pole.uniq
  have p : 0 < (slip i).oldX := mon_pos _
  apply (((link i).oldX.pow _).inv (pow_pos p _).ne').congr
  filter_upwards [first_ev hi] with u e
  dsimp only [raw, Almanac.make, Almanac.widths]
  rw [ite_eq_left l]
  exact (ite_eq_right (mt e.mp h)).symm

theorem twin_first (hi : Run i) (h : (slip i).age = 0) :
    (slip i).width.twin = ((slip i).X ^ c 78)⁻¹ := by
  apply (link i).width.twin.uniq
  have p : 0 < (slip i).X := mon_pos _
  apply (((link i).X.pow _).inv (pow_pos p _).ne').congr
  filter_upwards [first_ev hi] with u e
  dsimp only [raw, Almanac.make, Almanac.widths]
  rw [ite_eq_left l]
  exact (ite_eq_left (e.mpr h)).symm

theorem twin_after (hi : Run i) (h : (slip i).age ≠ 0) :
    (slip i).width.twin = ((slip i).oldX ^ c 80)⁻¹ := by
  apply (link i).width.twin.uniq
  have p : 0 < (slip i).oldX := mon_pos _
  apply (((link i).oldX.pow _).inv (pow_pos p _).ne').congr
  filter_upwards [first_ev hi] with u e
  dsimp only [raw, Almanac.make, Almanac.widths]
  rw [ite_eq_left l]
  exact (ite_eq_right (mt e.mp h)).symm

/-! ## Fees by period -/

omit l [Bell] [AlmanacTables] in
theorem stamp_mild (h : ¬ Late) (n : ℕ) : Stamp n (scale ^ n) := by
  simpa only [dw_early h, one_mul] using stamp_scale.pow n

omit l [Request] [Design] [Block] [Forecast] [Desk] [Calendar] [Bell] [AlmanacTables] in
theorem stamp_inverse (r : ℝ) (n : ℕ) :
    Stamp (r*n) (mon (-r) ^ n)⁻¹ := by
  simpa only [neg_mul, neg_neg] using ((Tag.mon (-r)).pow n).inv

theorem stamp_wide_mild (hi : Run (i+1)) (h : yr i ≤ 18) :
    Stamp (s (274 + yr i)) (slip i).width.wide := by
  rw [wide_mild l hi h]
  exact stamp_mild (yr_early hi (by omega)) _

theorem fee_wide_mild (hi : Run (i+1)) (h : yr i ≤ 18) :
    wide i = s (274 + yr i) :=
  (stamp_wide_mild l hi h).fee

theorem stamp_wide_mass (hi : Run (i+1)) (h : yr i = 19) :
    Stamp (s 800) (slip i).width.wide := by
  rw [wide_mass l hi h]
  exact stamp_mild (yr_early hi (by omega)) _

theorem fee_wide_mass (hi : Run (i+1)) (h : yr i = 19) :
    wide i = s 800 :=
  (stamp_wide_mass l hi h).fee

theorem stamp_wide_gap (hi : Run (i+1)) (h : yr i = 20) :
    Stamp (gapFee + s 294) (slip i).width.wide := by
  rw [wide_gap l hi h]
  exact stamp_gap.mul (stamp_mild (yr_early hi (by omega)) _)

theorem fee_wide_gap (hi : Run (i+1)) (h : yr i = 20) :
    wide i = gapFee + s 294 :=
  (stamp_wide_gap l hi h).fee

theorem stamp_wide_lag (hi : Run (i+1)) (h : 21 ≤ yr i) :
    Stamp (xw (i-19)) (slip i).width.wide := by
  rw [wide_lag l hi h]
  exact Tag.mon _

theorem fee_wide_lag (hi : Run (i+1)) (h : 21 ≤ yr i) :
    wide i = xw (i-19) :=
  (stamp_wide_lag l hi h).fee

theorem stamp_deep_mild (hi : Run (i+1)) (h : yr i < 10) :
    Stamp (s (640 + yr i)) (slip i).width.deep := by
  rw [deep_mild l hi h]
  exact stamp_mild (yr_early hi (by omega)) _

theorem fee_deep_mild (hi : Run (i+1)) (h : yr i < 10) :
    deep i = s (640 + yr i) :=
  (stamp_deep_mild l hi h).fee

theorem stamp_deep_lag (hi : Run (i+1)) (h : 10 ≤ yr i) :
    Stamp (xw (i-10)) (slip i).width.deep := by
  rw [deep_lag l hi h]
  exact Tag.mon _

theorem fee_deep_lag (hi : Run (i+1)) (h : 10 ≤ yr i) :
    deep i = xw (i-10) :=
  (stamp_deep_lag l hi h).fee

theorem stamp_pole_first (hi : Run i) (h : (slip i).age = 0) :
    Stamp (s 299) (slip i).width.pole := by
  rw [pole_first l hi h]
  exact stamp_mild (hi.early (h ▸ by decide)) _

theorem fee_pole_first (hi : Run i) (h : (slip i).age = 0) :
    (slip i).fee.pole = s 299 :=
  (stamp_pole_first l hi h).fee

theorem stamp_pole_after (hi : Run i) (h : (slip i).age ≠ 0) :
    Stamp ((slip i).old * c 84) (slip i).width.pole := by
  rw [pole_after l hi h]
  exact stamp_inverse ..

theorem fee_pole_after (hi : Run i) (h : (slip i).age ≠ 0) :
    (slip i).fee.pole = (slip i).old * c 84 :=
  (stamp_pole_after l hi h).fee

theorem stamp_twin_first (hi : Run i) (h : (slip i).age = 0) :
    Stamp ((slip i).x * c 78) (slip i).width.twin := by
  rw [twin_first l hi h]
  exact stamp_inverse ..

theorem fee_twin_first (hi : Run i) (h : (slip i).age = 0) :
    (slip i).fee.twin = (slip i).x * c 78 :=
  (stamp_twin_first l hi h).fee

theorem stamp_twin_after (hi : Run i) (h : (slip i).age ≠ 0) :
    Stamp ((slip i).old * c 80) (slip i).width.twin := by
  rw [twin_after l hi h]
  exact stamp_inverse ..

theorem fee_twin_after (hi : Run i) (h : (slip i).age ≠ 0) :
    (slip i).fee.twin = (slip i).old * c 80 :=
  (stamp_twin_after l hi h).fee

omit l in
theorem wide_cases (i : ℤ) :
    yr i ≤ 18 ∨ yr i = 19 ∨ yr i = 20 ∨ 21 ≤ yr i := by omega

theorem stamp_wide (hi : Run (i+1)) : Stamp (wide i) (slip i).width.wide := by
  rcases wide_cases i with h|h|h|h
  · exact (stamp_wide_mild l hi h).fee_spec
  · exact (stamp_wide_mass l hi h).fee_spec
  · exact (stamp_wide_gap l hi h).fee_spec
  · exact (stamp_wide_lag l hi h).fee_spec

theorem stamp_deep (hi : Run (i+1)) : Stamp (deep i) (slip i).width.deep := by
  rcases lt_or_ge (yr i) 10 with h|h
  · exact (stamp_deep_mild l hi h).fee_spec
  · exact (stamp_deep_lag l hi h).fee_spec

omit l

theorem width_disk (hl : lane ≠ .main) (i : ℤ) :
    (slip i).width = ⟨1, 1, 1, 1, 1, 1, 1⟩ :=
  ((link i).width.congr (s := fun [_] => ⟨1,1,1,1,1,1,1⟩)
    (.of_forall (ite_eq_right hl))).uniq ⟨.one, .one, .one, .one, .one, .one, .one⟩

theorem fee_disk (hl : lane ≠ .main) (i : ℤ) :
    (slip i).fee = ⟨0, 0, 0, 0, 0, 0, 0⟩ := by
  change fees (slip i).width = _
  rw [width_disk hl]
  simp only [fees, Tag.one.fee]

theorem stamps (hi : Run i) : (slip i).width.Stamps (slip i).fee := by
  by_cases l : lane ≠ .main
  · rw [width_disk l, fee_disk l]
    exact ⟨.one, .one, .one, .one, .one, .one, .one⟩
  push Not at l
  refine ⟨stamp_wide l hi.next, ?_, ?_, stamp_deep l hi.next, ?_, ?_, ?_⟩
  · rw [past_width, past_fee]
    exact stamp_wide l (hi.mono (by omega))
  · rw [narrow_width, narrow_fee]
    exact stamp_wide l (hi.mono (by omega))
  · rw [finer_width, finer_fee]
    exact stamp_deep l (hi.mono (by omega))
  · by_cases h : (slip i).age = 0
    · exact (stamp_pole_first l hi h).fee_spec
    · exact (stamp_pole_after l hi h).fee_spec
  · by_cases h : (slip i).age = 0
    · exact (stamp_twin_first l hi h).fee_spec
    · exact (stamp_twin_after l hi h).fee_spec

end Calendar

/-! ## Tools for fee comparisons -/

namespace Calendar
section
variable [Request] [Design]

/-- Large absolute ratio used in separation statements. -/
abbrev margin : ℝ := c 200

theorem margin_large : 1.7 < margin := by eprice []

theorem margin_one : 1 < margin := lt_trans (by norm_num) margin_large
theorem margin_pos : 0 < margin := zero_lt_one.trans margin_one

theorem margin_mul {x : ℝ} (p : 0 < x) : x < x * margin :=
  lt_mul_of_one_lt_right p margin_one

variable [Block]

omit [Request] [Design] [Block] in
private theorem si_valid (i : ℤ) (hi : 0 ≤ i) (h : i ≤ 1000) : Slot.Valid i :=
  ⟨by exact_mod_cast hi, by exact_mod_cast h, by rw [Rat.den_intCast]; decide⟩

theorem si_gap (i j : ℤ) (a : 200 < i) (b : j ≤ 1000) (g : i < j) :
    (s i : ℝ) * margin < s j := by
  have p := si_valid i (by omega) (by omega)
  have q := si_valid j (by omega) b
  have r : Slot.Coarse 200 := by decide
  have h : c 200 ≤ s i := by
    rw [← s_eq_c r]
    exact (Slot.lt_step _).le.trans (s_step r.1 p (by exact_mod_cast a))
  have zn (k : ℕ) (p : k ≠ 0) : 2 ≤ (2:ℕ)^k := Nat.le_self_pow p 2
  have z : 2 ≤ s i + 2^4096 :=
    le_add_of_nonneg_of_le (Nat.zero_le _) (zn 4096 (by decide))
  unfold margin
  rw [← Nat.cast_mul, Nat.cast_lt]
  calc
    _ ≤ (s i)^2 := by rw [sq]; exact Nat.mul_le_mul_left _ h
    _ ≤ _ := Nat.pow_le_pow_right (s_pos p) z
    _ < Slot.step (s i) := Slot.pow_step _
    _ ≤ _ := s_step p q (by exact_mod_cast g)

theorem si_le (i j : ℤ) (a : 0 ≤ i) (b : j ≤ 1000) (g : i ≤ j) :
    (s i : ℝ) ≤ s j := by
  rcases g.eq_or_lt with rfl | f
  · exact le_rfl
  exact Nat.cast_le.mpr ((Slot.lt_step _).le.trans
    (s_step (si_valid _ a (by omega)) (si_valid _ (by omega) b) (by exact_mod_cast f)))

end

section
variable [Request] [Design] [Forecast] [Zoom] [Desk] [Compact]

theorem xw_gap {i j : ℤ} (g : i < j) : xw i * margin < xw j := by
  refine lt_of_lt_of_le ?_ (xw_strictMono.monotone (show i+1 ≤ j from by omega))
  rw [xw_next]
  exact mul_lt_mul_of_pos_left (by eprice []) (xw_pos i)

/-- The stride accumulated in a lag costs less than a single higher slot. -/
private theorem xw_lag_aux (i : ℤ) (n : ℕ) :
    xw i ≤ xw (i-n) * ((menu i).ratio : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have y := xw_next (i-(n+1 : ℕ))
    rw [show i - (n+1 : ℕ) + 1 = i-n from by omega] at y
    have a := menu_le i (i-(n+1 : ℕ)) 240
    rw [show (i-(n+1 : ℕ)-i).toNat = 0 from by omega, add_zero] at a
    refine ih.trans ?_
    rw [y, mul_assoc, pow_succ']
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a) (by positivity)) (xw_pos _).le

theorem xw_lag {i j : ℤ} (g : i-30 ≤ j) :
    xw i / (menu i).v 240.1 < xw j := by
  refine lt_of_lt_of_le ?_ (xw_strictMono.monotone g)
  rw [div_lt_iff₀ (by eprice [])]
  exact (xw_lag_aux i 30).trans_lt
    (mul_lt_mul_of_pos_left (by eprice []) (xw_pos _))

end

variable [Request] [Design] [Forecast] [Zoom] [Desk] [Compact] [Block] [Calendar]
  [Forecast.Ready]

variable (l : lane = .main)
include l

/-! ## Bounds relative to block slots -/

theorem xw_after (i : ℤ) (h : Ev (2 ≤ here.i+i)) :
    mw * 3 * margin < xw i := by
  rcases dw_cases with e | ⟨e, _⟩
  · simpa only [mw, e, zero_mul] using xw_pos i
  refine lt_of_lt_of_le ?_ (xw_ge 2 h)
  unfold mw
  rw [e, l]
  dsimp only [Lane.startWt]
  eprice []

/-- After the first pair of frequency scales we reach the mass power.
Conversely, even unusual block slots (below the mass slot) are much
less than a frequency power throughout, for main. -/
theorem xw_all {i : ℤ} (hi : Run (i+1)) :
    dw * s 790 < xw i / (menu i).v 245 := by
  rcases dw_cases with e | ⟨e, he⟩
  · rw [e, zero_mul]
    exact div_pos (xw_pos _) (by eprice [])
  have := initial he
  have h := xw_ge 0 hi
  rw [xw_next, l, pow_zero, e, Initial.all_first] at h
  dsimp only [Lane.startWt] at h
  rw [e, Initial.all_first]
  eprice [h]

theorem xw_slot {i : ℤ} (hi : Run (i+1)) : dw * s 790 < xw i :=
  (xw_all l hi).trans (div_lt_self (xw_pos _) (by eprice []))

theorem xw_deep_slot {i : ℤ} (hi : Run (i+1)) :
    dw * s 649 * margin < xw i := by
  refine lt_of_le_of_lt ?_ (xw_slot l hi)
  eprice [dw_nonneg]

theorem xw_small (i : ℤ) (h : Ev (here.i+i ≤ 30)) :
    xw i < s 810 ∧ xw i / (menu i).v 240.1 < mw := by
  have he := early_of_le _ h
  have := initial he
  have a := xw_le 30 h
  rw [l] at a
  dsimp only [Lane.startWt] at a
  unfold mw
  rw [dw_early he, Initial.all_first]
  eprice [a]

omit l

variable [Bell] [AlmanacTables] {i j : ℤ}

omit [Compact] [Forecast.Ready] in
theorem yr_ge (hi : Run (i+1)) : Ev (yr i ≤ here.i+i) :=
  (yr_ev hi).mono (by intro u a; omega)

/-! ## Wide spacings -/

include l

omit [Compact] [Forecast.Ready] in
theorem wide_mild_band (hi : Run (i+1)) (h : yr i ≤ 18) :
    (s 273 : ℝ) ≤ wide i ∧ wide i ≤ s 292 := by
  have y := yr_range i
  rw [fee_wide_mild l hi h]
  have a := si_le 273 (274+yr i) (by decide) (by omega) (by omega)
  have b := si_le (274+yr i) 292 (by omega) (by decide) (by omega)
  simpa only [Int.cast_add, Int.cast_ofNat] using And.intro a b

omit [Compact] [Forecast.Ready] in
theorem wide_gap_band (hi : Run (i+1)) (h : yr i = 20) :
    (s 800 : ℝ) * 1.7 < wide i ∧ wide i < mw * 3 := by
  have a := gapFee_bounds
  rw [fee_wide_gap l hi h]
  unfold mw at a ⊢
  rw [dw_early (yr_early hi (by omega))] at a ⊢
  eprice [a]

theorem wide_lag_lb (hi : Run (i+1)) (h : 21 ≤ yr i) :
    mw * 3 * margin < wide i := by
  rw [fee_wide_lag l hi h]
  exact xw_after l _ ((yr_ge hi).mono (by intro u a; omega))

theorem wide_hot (hi : Run (i+1)) (h : 19 ≤ yr i) :
    mw ≤ wide i ∧ 0 < wide i := by
  rcases (show yr i = 19 ∨ yr i = 20 ∨ 21 ≤ yr i from by omega) with a|a|a
  · unfold mw
    rw [fee_wide_mass l hi a, dw_early (yr_early hi (by omega)), one_mul]
    exact ⟨le_rfl, Nat.cast_pos.mpr (s_pos (by decide))⟩
  · unfold mw
    rw [dw_early (yr_early hi (by omega))]
    eprice [(wide_gap_band l hi a).1]
  · eprice [wide_lag_lb l hi a, dw_nonneg]

theorem wide_lb (hi : Run (i+1)) : dw * s 272 < wide i := by
  rcases le_or_gt (yr i) 18 with h|h
  · rw [dw_early (yr_early hi (by omega))]
    eprice [(wide_mild_band l hi h).1]
  · eprice [wide_hot l hi (by omega)]

theorem wide_pos (hi : Run (i+1)) : 0 < wide i :=
  lt_of_le_of_lt (mul_nonneg dw_nonneg (Nat.cast_nonneg _)) (wide_lb l hi)

omit [Compact] [Forecast.Ready] in
theorem wide_pre_lag (hi : Run (i+1)) (h : yr i ≤ 20) :
    wide i < mw * 3 := by
  have e := dw_early (yr_early hi (by omega))
  rcases wide_cases i with a|a|a|a
  · eprice [(wide_mild_band l hi a).2, e]
  · rw [fee_wide_mass l hi a]
    eprice [e]
  · exact (wide_gap_band l hi a).2
  · omega

/-- Other than the tidal-gap transition, absolute spacing between fees. -/
theorem wide_separated (hi : Run (i+1)) (g : i < j)
    (h : ¬ (yr i = 19 ∧ yr j = 20)) : wide i * margin < wide j := by
  have y := yr_shift hi g.le
  have hj : Run (j+1) := hi.mono (by omega)
  rcases lt_or_ge (yr i) 19 with a|a
  · have m : yr i ≤ 18 := by omega
    rcases le_or_gt (yr j) 18 with b|b
    · have t := yr_range i
      rw [fee_wide_mild l hi m, fee_wide_mild l hj b]
      simpa only [Int.cast_add, Int.cast_ofNat] using
        si_gap (274+yr i) (274+yr j) (by omega) (by omega) (by omega)
    · have e := dw_early (yr_early hi (by omega))
      eprice [(wide_mild_band l hi m).2, e, (wide_hot l hj (by omega)).1]
  have z : 21 ≤ yr j := by omega
  rcases le_or_gt (yr i) 20 with b|b
  · exact (mul_lt_mul_of_pos_right (wide_pre_lag l hi b) margin_pos).trans
      (wide_lag_lb l hj z)
  rw [fee_wide_lag l hi (by omega), fee_wide_lag l hj z]
  exact xw_gap (by omega)

theorem wide_step (hi : Run (i+1)) (g : i < j) : wide i * 1.7 < wide j := by
  by_cases h : yr i = 19 ∧ yr j = 20
  · rw [fee_wide_mass l hi h.1]
    exact (wide_gap_band l (hi.mono (by omega)) h.2).1
  exact (mul_lt_mul_of_pos_left margin_large (wide_pos l hi)).trans (wide_separated l hi g h)

theorem wide_skip (hi : Run (i+1)) (g : i+1 < j) : wide i * margin < wide j := by
  have y := yr_shift hi (show i ≤ j by omega)
  exact wide_separated l hi (by omega) (by omega)

/-- Even allowing some neighboring years and the high cutoff slots,
the steep widths have high cost. -/
theorem wide_steep (hi : Run (i+1)) (h : 19 ≤ yr i) (g : j ≤ i+10) :
    xw j / (menu j).v 240.1 < wide i := by
  rcases le_or_gt (yr i) 20 with b|b
  · exact (xw_small l _ ((yr_ev hi).mono (by intro u a; omega))).2.trans_le
      (wide_hot l hi h).1
  · rw [fee_wide_lag l hi (by omega)]
    exact xw_lag (by omega)

/-! ## Deep spacings -/

omit [Compact] [Forecast.Ready] in
theorem deep_mild_band (hi : Run i) (h : yr i < 10) :
    (s 640 : ℝ) ≤ deep i ∧ deep i ≤ s 649 := by
  have y := yr_nonneg hi
  rw [fee_deep_mild l hi.next h]
  have a := si_le 640 (640+yr i) (by decide) (by omega) (by omega)
  have b := si_le (640+yr i) 649 (by omega) (by decide) (by omega)
  simpa only [Int.cast_add, Int.cast_ofNat] using And.intro a b

theorem deep_lag_lb (hi : Run i) (h : 10 ≤ yr i) :
    dw * s 790 < deep i := by
  rw [fee_deep_lag l hi.next h]
  exact xw_slot l ((yr_ge hi.next).mono (by intro u a; omega))

theorem deep_lb (hi : Run i) : dw * s 639 < deep i := by
  rcases lt_or_ge (yr i) 10 with a|a
  · rw [dw_early (yr_early hi.next (by omega))]
    eprice [(deep_mild_band l hi a).1]
  · eprice [deep_lag_lb l hi a, dw_nonneg]

theorem deep_pos (hi : Run i) : 0 < deep i :=
  lt_of_le_of_lt (mul_nonneg dw_nonneg (Nat.cast_nonneg _)) (deep_lb l hi)

theorem deep_separated (hi : Run i) (g : i < j) :
    deep i * margin < deep j := by
  have hj : Run j := hi.mono g.le
  have y := yr_shift hi.next g.le
  rcases lt_or_ge (yr i) 10 with a|a
  · rcases lt_or_ge (yr j) 10 with b|b
    · have t := yr_nonneg hi
      rw [fee_deep_mild l hi.next a, fee_deep_mild l hj.next b]
      simpa only [Int.cast_add, Int.cast_ofNat] using
        si_gap (640+yr i) (640+yr j) (by omega) (by omega) (by omega)
    · have e := dw_early (yr_early hi.next (by omega))
      eprice [(deep_mild_band l hi a).2, e, deep_lag_lb l hj b]
  rw [fee_deep_lag l hi.next a, fee_deep_lag l hj.next (by omega)]
  exact xw_gap (by omega)

omit [Forecast.Ready] in
theorem deep_steep (hi : Run (i+1)) (h : 10 ≤ yr i) (g : j ≤ i+20) :
    xw j / (menu j).v 240.1 < deep i := by
  rw [fee_deep_lag l hi h]
  exact xw_lag (by omega)

/-! ## Interlacing -/

theorem wide_deep (hi : Run (i+1)) (hj : Run j) (g : i ≤ j+7) :
    wide i * margin < deep j := by
  rcases le_or_gt (yr i) 18 with a|a
  · have e := dw_early (yr_early hi (by omega))
    eprice [(wide_mild_band l hi a).2, e, deep_lb l hj]
  have yj : Ev (12 ≤ here.i+j) := (yr_ge hi).mono (by intro u b; omega)
  obtain ⟨_, t, y⟩ := (yj.and (yr_ev hj.next)).exists_point
  rw [fee_deep_lag l hj.next (by omega)]
  rcases le_or_gt (yr i) 20 with b|b
  · exact (mul_lt_mul_of_pos_right (wide_pre_lag l hi b) margin_pos).trans
      (xw_after l _ (yj.mono (by intro u d; omega)))
  rw [fee_wide_lag l hi (by omega)]
  exact xw_gap (by omega)

theorem deep_x (hi : Run i) (hj : Run (j+1)) (g : i ≤ j+9) :
    deep i * margin < xw j := by
  rcases lt_or_ge (yr i) 10 with a|a
  · have e := dw_early (yr_early hi.next (by omega))
    eprice [(deep_mild_band l hi a).2, e, xw_deep_slot l hj]
  rw [fee_deep_lag l hi.next a]
  exact xw_gap (by omega)

theorem wide_pole (hi : Run (i+1)) (hj : Run j) (g : i ≤ j+7) :
    wide i * margin < (slip j).fee.pole := by
  by_cases h : (slip j).age = 0
  · obtain ⟨_, yi, yj⟩ := ((yr_ge hi).and (hj.start h)).exists_point
    rw [fee_pole_first l hj h]
    eprice [(wide_mild_band l hi (by omega)).2]
  rw [fee_pole_after l hj h]
  have a := wide_deep l hi hj g
  have b : deep j * margin < (slip j).old :=
    deep_x l hj (j := j-1) (hj.mono (by omega)) (by omega)
  eprice [a, b, deep_pos l hj]

end Calendar

/-! ## A priori budget for loops depending on width ratios -/

variable [Request] [Design] [Forecast] [Block]

/-- An overestimate, known from block and menu alone. -/
abbrev Menu.lost (m : Menu) : ℕ := s 850 * m.v 245

theorem Menu.lt_lost (m : Menu) : m.v 240.1 < m.lost :=
  (show m.v 240.1 < m.v 245 by eprice []).trans_le
    (Nat.le_mul_of_pos_left _ (s_pos (by decide)))

theorem Menu.lost_pos (m : Menu) : 0 < m.lost :=
  (Nat.zero_le _).trans_lt m.lt_lost

namespace Calendar

variable [Zoom] [Desk] [Compact] [Calendar] [Forecast.Ready]
  [Bell] [AlmanacTables] {i j : ℤ}

theorem wide_budget (l : lane = .main) (hi : Run (i+1)) (g : j ≤ i+10) :
    xw j / (menu j).lost < wide i := by
  rcases le_or_gt (yr i) 18 with a|a
  · have := initial (yr_early hi (by omega))
    have b := (xw_small l j ((yr_ev hi).mono (by intro u y; omega))).1
    rw [Initial.all_first]
    eprice [b, (wide_mild_band l hi a).1]
  exact (div_lt_div_of_pos_left (xw_pos _) (by eprice [])
    (Nat.cast_lt.mpr (menu j).lt_lost)).trans (wide_steep l hi (by omega) g)

theorem past_budget (l : lane = .main) (hi : Run i) :
    (slip i).x / (slip i).page.lost < (slip i).fee.past := by
  rw [past_fee]
  exact wide_budget l (j := i) (hi.mono (by omega)) (by omega)

end Calendar
end

/-!
## Calendar cuts

Recall the advancing apertures with interlaced widths of ADS rgeo,
including the special startup sequence for matching the slow optical
inputs, the tidal-gap transition (roptic), and the fixed lags.
Here we package some arithmetic consequences for one or two years.
The widths, in order of increasing fees, are:

* past, wide, narrow, deep, finer
* pole comes after narrow (after finer, except on first year)
-/

open Ultra ZoomCalc Stage Desk

variable [Request] [Design] [Forecast]

namespace Slip
open Calendar (margin)

variable [Zoom]

/-- General calendar cut. -/
structure Cut (a : Slip) : Prop extends Normal a where
  old_pos : 0 < a.old
  page : a.oldPage.Next a.page
  rate : a.x = a.old * a.oldPage.ratio
  stamps : a.width.Stamps a.fee

/-- Cut for the main lane. Includes some explicit formulas for fees
and separation inequalities between them.

The 'steep' fields indicate widths that are already quite expensive;
the mild sides of the bounds are elsewhere (using the block slots).
-/
structure Tailored (a : Slip) : Prop extends Cut a where
  twin_first (h : a.age = 0) : a.fee.twin = a.x * c 78
  twin_after (h : a.age ≠ 0) : a.fee.twin = a.old * c 80
  pole_after (h : a.age ≠ 0) : a.fee.pole = a.old * c 84
  past_pos : 0 < a.fee.past
  past_wide : a.fee.past * 1.7 < a.fee.wide
  past_margin (h : a.age ≠ 20) : a.fee.past * margin < a.fee.wide
  wide_narrow : a.fee.wide * margin < a.fee.narrow
  narrow_deep : a.fee.narrow * margin < a.fee.deep
  deep_finer : a.fee.deep * margin < a.fee.finer
  finer_old : a.fee.finer * margin < a.old
  narrow_pole : a.fee.narrow * margin < a.fee.pole
  pole_deep (h : a.age = 0) : a.fee.pole * margin < a.fee.deep
  past_steep (h : 20 ≤ a.age.val) : a.x / a.page.v 240.1 < a.fee.past
  wide_steep (h : 19 ≤ a.age.val) : a.x / a.page.v 240.1 < a.fee.wide
  narrow_steep (h : 15 ≤ a.age.val) : a.x / a.page.v 240.1 < a.fee.narrow
  deep_steep (h : 10 ≤ a.age.val) : a.x / a.page.v 240.1 < a.fee.deep
  finer_steep (h : 6 ≤ a.age.val) : a.x / a.page.v 240.1 < a.fee.finer

/-- Move by one year. -/
structure SendsTo (a b : Slip) : Prop where
  page : b.oldPage = a.page
  old : b.old = a.x
  oldX : b.oldX = a.X
  x : b.x = a.f
  X : b.X = a.X ^ a.page.ratio
  age : b.age.val = min (a.age.val+1) 31
  odd : b.odd = (!a.odd)
  past : b.width.past = a.width.wide
  past_fee : b.fee.past = a.fee.wide

theorem SendsTo.age_ne_zero {a b : Slip} (h : a.SendsTo b) : b.age ≠ 0 := by
  have := h.age
  omega

/-- Further inequalities spanning two years on main. -/
structure Interlace (a b : Slip) : Prop extends SendsTo a b where
  wide_narrow : b.fee.wide * margin < a.fee.narrow
  narrow : a.fee.narrow * 1.7 < b.fee.narrow
  narrow_margin (h : a.age ≠ 15) : a.fee.narrow * margin < b.fee.narrow
  narrow_deep : b.fee.narrow * margin < a.fee.deep
  narrow_pole : b.fee.narrow * margin < a.fee.pole
  deep : a.fee.deep * margin < b.fee.deep
  deep_finer : b.fee.deep * margin < a.fee.finer
  finer : a.fee.finer * margin < b.fee.finer
  finer_old : b.fee.finer * margin < a.old

/-- Some further bounds using the ambient block. Weight `d₀` is
`Calendar.dw`. It is 1 until we are unlimited years into the run. -/
structure Patterns [Block] (d₀ : ℝ) (a : Slip) : Prop where
  past_budget : a.x / a.page.lost < a.fee.past
  past_lb : d₀ * s 272 < a.fee.past
  deep_lb : d₀ * s 639 < a.fee.deep
  pole_first (h : a.age = 0) : a.fee.pole = s 299
  past_mild (h : a.age.val ≤ 19) : a.fee.past ≤ s 292
  wide_mild (h : a.age.val ≤ 18) : a.fee.wide ≤ s 292
  narrow_mild (h : a.age.val ≤ 14) : a.fee.narrow ≤ s 292
  deep_mild (h : a.age.val < 10) : a.fee.deep ≤ s 649
  finer_mild (h : a.age.val < 6) : a.fee.finer ≤ s 649
  x_base : d₀ * s 790 < a.x / a.page.v 245
  d_cases : (d₀ = 0 ∧ a.age.val = 31) ∨
    (d₀ = 1 ∧ a.page = firstMenu ∧ a.oldPage = firstMenu)

end Slip

variable [Block]

namespace Calendar

variable [Zoom] [Desk] [Calendar] [Bell] [AlmanacTables] {i : ℤ}

theorem year_oldX (i : ℤ) :
    Ev ((raw i).oldX = stepR (-(slip i).old)) := by
  filter_upwards [X_shift (i-1)] with u h
  rw [sub_eq_add_neg, Mark.shift_add] at h
  exact h

theorem year_X (i : ℤ) :
    Ev ((raw i).X = stepR (-(slip i).x)) := X_shift i

variable [Compact]

theorem cut (hi : Run i) : (slip i).Cut where
  toNormal := normal i
  old_pos := xw_pos _
  page := by
    have h := menu_next (i-1)
    rw [sub_add_cancel] at h
    exact h
  rate := by
    have h := xw_next (i-1)
    rw [sub_add_cancel] at h
    exact h
  stamps := stamps hi

theorem year_X_pow (i : ℤ) :
    Ev ((raw (i+1)).X = (raw i).X ^ (slip i).page.ratio) := by
  filter_upwards [stride_shift i] with u e
  change (here.shift (i+1)).X = (here.shift i).X ^ _
  rw [Mark.X_shift_one, Mark.F_eq, e, stride, Compact.compact]
  rfl

theorem X_pow (i : ℤ) :
    (slip (i+1)).X = (slip i).X ^ (slip i).page.ratio :=
  ((link _).X.congr (year_X_pow i)).uniq ((link i).X.pow _)

theorem sendsTo (hi : Run i) : (slip i).SendsTo (slip (i+1)) where
  page := congrArg menu (add_sub_cancel_right i 1)
  old := congrArg xw (add_sub_cancel_right i 1)
  oldX := congrArg (fun i => mon (-xw i)) (add_sub_cancel_right i 1)
  x := (f_eq i).symm
  X := X_pow i
  age := hi.age_next
  odd := odd_next i
  past := (past_width _).trans (by rw [add_sub_cancel_right])
  past_fee := (past_fee _).trans (by rw [add_sub_cancel_right])

omit [Compact] in
theorem yr_past (hi : Run i) :
    min (yr (i-1)+1) 31 = (slip i).age.val := by
  rw [← yr_next (hi.mono (by omega)), sub_add_cancel, yr_age hi]

omit [Compact] in
theorem yr_four (hi : Run i) :
    yr (i+4) = min ((slip i).age.val + (4:ℤ)) 31 := by
  rw [yr_shift hi.next (by omega), add_sub_cancel_left, yr_age hi]

variable [Forecast.Ready] (l : lane = .main)
include l

theorem pole_deep (hi : Run i) (h : (slip i).age = 0) :
    (slip i).fee.pole * margin < deep i := by
  have e := deep_lb l hi
  rw [dw_early (hi.early (h ▸ by decide))] at e
  rw [fee_pole_first l hi h]
  eprice [e]

theorem tailored (hi : Run i) : (slip i).Tailored := by
  have bp := yr_past hi
  have bw := yr_age hi
  have bn := yr_four hi
  have hp : Run (i-1+1) := hi.mono (by omega)
  have hn : Run (i+4) := hi.mono (by omega)
  refine {
    toCut := cut hi
    twin_first := fee_twin_first l hi
    twin_after := fee_twin_after l hi
    pole_after := fee_pole_after l hi
    pole_deep := pole_deep l hi
    past_pos := by rw [past_fee]; exact wide_pos l hp
    past_wide := by
      rw [past_fee]
      exact wide_step l hp (j := i) (by omega)
    past_margin h := by
      rw [past_fee]
      exact wide_separated l hp (j := i) (by omega) (by omega)
    wide_narrow := by
      rw [narrow_fee]
      exact wide_skip l hi.next (by omega)
    narrow_deep := by
      rw [narrow_fee]
      exact wide_deep l hn.next hi (by omega)
    deep_finer := by
      rw [finer_fee]
      exact deep_separated l hi (by omega)
    finer_old := by
      rw [finer_fee]
      exact deep_x l hn hp (by omega)
    narrow_pole := by
      rw [narrow_fee]
      exact wide_pole l hn.next hi (by omega)
    past_steep h := by
      rw [past_fee]
      exact wide_steep l hp (by omega) (j := i) (by omega)
    wide_steep h := wide_steep l hi.next (by omega) (j := i) (by omega)
    narrow_steep h := by
      rw [narrow_fee]
      exact wide_steep l hn.next (by omega) (j := i) (by omega)
    deep_steep h := deep_steep l hi.next (by omega) (j := i) (by omega)
    finer_steep h := by
      rw [finer_fee]
      exact deep_steep l hn.next (by omega) (j := i) (by omega)
  }

theorem interlace (hi : Run i) : (slip i).Interlace (slip (i+1)) := by
  have bn := yr_four hi
  have hp : Run (i-1+1) := hi.mono (by omega)
  have h : Run (i+4) := hi.mono (by omega)
  have g : Run (i+1+4) := hi.mono (by omega)
  exact {
    toSendsTo := sendsTo hi
    wide_narrow := by
      rw [narrow_fee]
      exact wide_skip l hi.next.next (by omega)
    narrow := by
      rw [narrow_fee, narrow_fee]
      exact wide_step l h.next (by omega)
    narrow_margin ha := by
      rw [narrow_fee, narrow_fee]
      exact wide_separated l h.next (by omega) (by omega)
    narrow_deep := by
      rw [narrow_fee]
      exact wide_deep l g.next hi (by omega)
    narrow_pole := by
      rw [narrow_fee]
      exact wide_pole l g.next hi (by omega)
    deep := deep_separated l hi (j := i+1) (by omega)
    deep_finer := by
      rw [finer_fee]
      exact deep_separated l hi.next (by omega)
    finer := by
      rw [finer_fee, finer_fee]
      exact deep_separated l h (by omega)
    finer_old := by
      rw [finer_fee]
      exact deep_x l g hp (by omega)
  }

theorem patterns (hi : Run i) : (slip i).Patterns dw := by
  have bp := yr_past hi
  have bw := yr_age hi
  have bn := yr_four hi
  have hp : Run (i-1+1) := hi.mono (by omega)
  have hn : Run (i+4) := hi.mono (by omega)
  exact {
    past_budget := past_budget l hi
    past_lb := by rw [past_fee]; exact wide_lb l hp
    deep_lb := deep_lb l hi
    pole_first := fee_pole_first l hi
    past_mild h := by
      rw [past_fee]
      exact (wide_mild_band l hp (by omega)).2
    wide_mild h := (wide_mild_band l hi.next (by omega)).2
    narrow_mild h := by
      rw [narrow_fee]
      exact (wide_mild_band l hn.next (by omega)).2
    deep_mild h := (deep_mild_band l hi (by omega)).2
    finer_mild h := by
      rw [finer_fee]
      exact (deep_mild_band l hn (by omega)).2
    x_base := xw_all l hi.next
    d_cases := by
      by_cases a : Late
      · left
        refine ⟨dw_late a, ?_⟩
        by_contra f
        exact hi.early (by omega) a
      · have := initial a
        exact Or.inr ⟨dw_early a, Initial.all_first _, Initial.all_first _⟩
  }

end Calendar

namespace Dawn

variable [Bell]

theorem cut (l : Lane) : (slip l).Cut :=
  letI := desk l
  letI := calendar l
  letI := AlmanacTables.dummy
  Calendar.cut Calendar.today

variable [Forecast.Ready]

theorem tailored : (slip .main).Tailored :=
  letI := desk .main
  letI := calendar .main
  letI := AlmanacTables.dummy
  Calendar.tailored rfl Calendar.today

theorem patterns : (slip .main).Patterns 1 := by
  let := desk .main
  let := calendar .main
  let := AlmanacTables.dummy
  have e : (Calendar.slip 0).age = 0 := age .main
  rw [← Calendar.dw_early (Calendar.today.early (e ▸ by decide))]
  exact Calendar.patterns rfl Calendar.today

end Dawn

omit [Block]

namespace Slip
open Calendar (margin)

variable [Zoom] {a : Slip}

theorem Cut.old_mul (h : a.Cut) : a.old * margin < a.x := by
  rw [h.rate]
  exact mul_lt_mul_of_pos_left (by eprice []) h.old_pos

namespace Tailored
variable (h : a.Tailored)
include h

theorem wide_pos : 0 < a.fee.wide := (mul_pos h.past_pos (by norm_num)).trans h.past_wide

theorem narrow_pos : 0 < a.fee.narrow :=
  (mul_pos h.wide_pos Calendar.margin_pos).trans h.wide_narrow

theorem deep_pos : 0 < a.fee.deep :=
  (mul_pos h.narrow_pos Calendar.margin_pos).trans h.narrow_deep

theorem finer_pos : 0 < a.fee.finer :=
  (mul_pos h.deep_pos Calendar.margin_pos).trans h.deep_finer

theorem pole_pos : 0 < a.fee.pole :=
  (mul_pos h.narrow_pos Calendar.margin_pos).trans h.narrow_pole

theorem pole_upper : a.fee.pole ≤ a.old * c 84 := by
  by_cases e : a.age = 0
  · eprice [h.pole_deep e, h.deep_finer, h.finer_old, h.old_pos]
  · exact (h.pole_after e).le

theorem twin_lower : a.old * c 80 ≤ a.fee.twin := by
  by_cases e : a.age = 0
  · eprice [h.twin_first e, h.old_mul, h.old_pos]
  · exact (h.twin_after e).ge

theorem twin_upper : a.fee.twin ≤ a.x * c 78 := by
  by_cases e : a.age = 0
  · exact (h.twin_first e).le
  · eprice [h.twin_after e, h.old_mul, h.old_pos]

theorem twin_pos : 0 < a.fee.twin := by eprice [h.old_pos, h.twin_lower]

/-- Fee chain, e.g. to use as one price hint. -/
theorem chain :
    0 < a.fee.past ∧
    a.fee.past * 1.7 < a.fee.wide ∧
    a.fee.wide * margin < a.fee.narrow ∧
    a.fee.narrow * margin < a.fee.deep ∧
    a.fee.deep * margin < a.fee.finer ∧
    a.fee.finer * margin < a.old ∧
    a.fee.narrow * margin < a.fee.pole ∧
    a.fee.pole ≤ a.old * c 84 ∧
    a.old * c 80 ≤ a.fee.twin ∧
    a.fee.twin ≤ a.x * c 78 ∧
    a.old * margin < a.x :=
  ⟨h.past_pos, h.past_wide, h.wide_narrow, h.narrow_deep, h.deep_finer, h.finer_old,
    h.narrow_pole, h.pole_upper, h.twin_lower, h.twin_upper, h.old_mul⟩

end Tailored
end Slip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
