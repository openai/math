module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Calendar.CodeCalendarAsymptotics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.Grid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CodeTune
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.Program
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUScale

/-!
# Instantiated calendar

Calendar and grid chosen in the ultrapower. Key compatibility:
the wavelength rate is simultaneously the grid's reference rate,
so grid scales are **exact** powers of wavelength; and cycle
duration is an integer multiple of log 2, enabling computation of
the slip counts by rational arithmetic.

See Va, Vb, Cg.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

open Filter

namespace Code.Grid

variable (x : Grid)

lemma two_le_gap : 2 + x.edge ≤ x.tile - x.edge := by
  have := x.b_pos
  have := x.tile_ge
  have := x.edge_le
  omega

lemma four_dvd_half {y : ℕ} (hy : 0 < y) : 4 ∣ x.half y := by
  rw [half_eq]
  apply Nat.pow_dvd_pow 2 (m := 2)
  exact ((Nat.le_add_right 2 _).trans x.two_le_gap).trans (Nat.le_mul_of_pos_right _ hy)

lemma four_dvd_inner {y : ℕ} (hy : 0 < y) : 4 ∣ x.inner y := by
  rw [inner_eq]
  apply Nat.pow_dvd_pow 2 (m := 2)
  exact Nat.le_sub_of_add_le (x.two_le_gap.trans (Nat.le_mul_of_pos_right _ hy))

end Code.Grid

namespace Calendar

/-- Rounding for slip count. -/
def slipRound (slope : ℝ) (y : ℕ) : ℕ := ⌊slope * y⌋₊ + 1

lemma slipRound_eq (a y) : slipRound a y = ⌊a * y⌋₊ + 1 := by
  rfl

lemma slipRound_pos (a y) : 0 < slipRound a y := Nat.succ_pos _

lemma slipRound_mem {a : ℝ} (ha : 0 ≤ a) {P : ℝ} (hp : 0 < P) (y : ℕ) :
    slipRound a y * P ∈ Set.Ioc (a * y * P) (a * y * P + P) := by
  rw [slipRound, Nat.cast_add, Nat.cast_one, ← add_one_mul]
  exact ⟨mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hp,
    mul_le_mul_of_nonneg_right
      (add_le_add_left (Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg _))) _) hp.le⟩

lemma eventually_slipRound_le (a : ℝ) : ∀ᶠ y in atTop, slipRound a y ≤ y ^ 2 := by
  filter_upwards [eventually_gt_atTop ⌈a⌉₊] with y hy
  have hp : 0 < y := (Nat.zero_le _).trans_lt hy
  have hf := Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.le_ceil a) (Nat.cast_nonneg y))
  rw [← Nat.cast_mul, Nat.floor_natCast] at hf
  rw [slipRound, sq]
  exact Nat.succ_le_of_lt (hf.trans_lt (Nat.mul_lt_mul_of_pos_right hy hp))

lemma h_rpow_of_rate (c : Calendar) {k : ℕ} {x : ℝ} (hk : (k : ℝ) = x * (256 * c.b)) (y : ℕ) :
    c.h y ^ x = (2 ^ (k * y))⁻¹ := by
  rw [Real.rpow_def_of_pos (c.h_pos y), c.log_h, c.L_eq, neg_mul, Real.exp_neg]
  have h : 0 < (2 : ℝ) ^ (k * y) := pow_pos zero_lt_two _
  conv_rhs => rw [← Real.exp_log h, Real.log_pow, Nat.cast_mul, hk]
  simp only [mul_comm, mul_left_comm, mul_assoc]

end Calendar

namespace Param

open Ultra

@[upar_def, expose] def bY : Hy ℕ := giant 1020 * giant 1030

lemma bY_pos [UIdx] : 0 < bY := Nat.mul_pos (giant_pos _) (giant_pos _)

lemma std_bY : Std 1030 bY :=
  ((std_giant (k := 1020) (by decide)).mono (by decide)).map₂
    (std_giant (by decide)) Nat.mul

lemma giant_dvd_bY : Ev (giant 1010 ∣ bY) := by
  filter_upwards [(std_giant (k := 1010) (by decide)).dvd_giant
    (show 1010 < 1020 by decide) (.of_forall (giant_pos _))] with i hi
  exact dvd_mul_of_dvd_left hi _

private lemma std_inj {α β : Type} (f : α → β) (hf : Function.Injective f)
    {k : ℕ} {x : Hy α} (hx : Std k (f x)) : Std k x := by
  have : Nonempty α := by
    obtain ⟨i, _⟩ := (eventually_true (f := uf)).exists
    exact ⟨@x i⟩
  obtain ⟨g, hg⟩ := hf.hasLeftInverse
  exact (hx.map g).congr (.of_forall (hg x))

/-! ## Grid -/

/-- Half the tile-rate gap; capped to ensure pointwise valid grid data. -/
@[expose] def pitchGap : Hy ℕ := min (128 * giant 1020) (16 * bY)

lemma pitchGap_pos [UIdx] : 0 < pitchGap :=
  lt_min (Nat.mul_pos (by decide) (giant_pos _)) (Nat.mul_pos (by decide) bY_pos)

lemma pitchGap_le [UIdx] : pitchGap ≤ 16 * bY := min_le_right _ _

lemma pitchGap_lt [UIdx] : pitchGap < 256 * bY :=
  pitchGap_le.trans_lt (Nat.mul_lt_mul_of_pos_right (by decide) bY_pos)

@[expose] def grid : Hy Code.Grid where
  b := bY
  edge := min (256 * giant 1030) (64 * bY)
  tile := 256 * bY - 2 * pitchGap
  pitch := 256 * bY - pitchGap
  b_pos := bY_pos
  edge_pos := lt_min (Nat.mul_pos (by decide) (giant_pos _)) (Nat.mul_pos (by decide) bY_pos)
  edge_le := min_le_right _ _
  tile_ge := by
    have := pitchGap_le
    omega
  tile_lt :=
    Nat.sub_lt_sub_left pitchGap_lt ((lt_add_of_pos_right _ pitchGap_pos).trans_eq (two_mul _).symm)
  pitch_lt := Nat.sub_lt (pitchGap_pos.trans pitchGap_lt) pitchGap_pos

lemma std_grid : Std 1030 grid := by
  apply std_inj (fun g => (g.b, g.edge, g.tile, g.pitch))
    (by rintro ⟨⟩ ⟨⟩; simp)
  dsimp only [grid, pitchGap]
  ustd [std_bY, std_giant (k := 1030) (by decide),
    (std_giant (k := 1020) (by decide)).mono (by decide)]

lemma grid_edge : Ev (grid.edge = 256 * giant 1030) := by
  filter_upwards [(Std.const 4).lt_giant (show 0 < 1020 by decide)] with i hi
  apply min_eq_left
  rw [bY, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hi.le)

lemma pitchGap_eq : Ev (pitchGap = 128 * giant 1020) := by
  filter_upwards [(Std.const 8).lt_giant (show 0 < 1030 by decide)] with i hi
  apply min_eq_left
  rw [bY, mul_comm (giant 1020), ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hi.le)

lemma grid_edge_real : Ev ((grid.edge : ℝ) = eR * (256 * bY)) := by
  filter_upwards [grid_edge] with i hi
  rw [hi, bY, eR, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, mul_left_comm _ 256,
    inv_mul_cancel_left₀ (Nat.cast_pos.mpr (giant_pos _)).ne']

lemma pitchGap_real : Ev ((pitchGap : ℝ) = σT * (128 * bY)) := by
  filter_upwards [pitchGap_eq] with i hi
  rw [hi, bY, σT, mul_comm (giant 1020), Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    mul_left_comm _ 128, inv_mul_cancel_left₀ (Nat.cast_pos.mpr (giant_pos _)).ne']

lemma grid_tile_real : Ev ((grid.tile : ℝ) = (1 - σT) * (256 * bY)) := by
  filter_upwards [pitchGap_real] with i hi
  have h : 2 * pitchGap ≤ 256 * bY := by
    have := pitchGap_le
    omega
  dsimp only [grid]
  rw [Nat.cast_sub h]
  push_cast
  rw [hi]
  ring

lemma grid_pitch_real : Ev ((grid.pitch : ℝ) = (1 - σPitch) * (256 * bY)) := by
  filter_upwards [pitchGap_real] with i hi
  dsimp only [grid]
  rw [Nat.cast_sub pitchGap_lt.le, Nat.cast_mul, Nat.cast_ofNat, hi, σPitch]
  ring

/-! ## Calendar -/

open Cal

variable [Device]

/-- Cycle period in log-2 units, enforcing pointwise positivity. -/
@[expose] def periodUnit : Hy ℕ := max Device.fw.P 1

lemma periodUnit_pos [UIdx] : 0 < periodUnit := le_max_right Device.fw.P 1

/-- Slip slope. -/
def slipSlope : Hy ℝ := t * (256 * bY) / periodUnit

lemma slipSlope_eq [UIdx] : slipSlope = t * (256 * bY) / periodUnit := by
  rfl

@[expose] def cal : Hy Calendar where
  stop := if Device.freeze then some Y else none
  b := bY
  P := periodUnit * Real.log 2
  r := r
  m := m
  groups := groups
  slip := Calendar.slipRound slipSlope
  b_pos := bY_pos
  P_pos := mul_pos (Nat.cast_pos.mpr periodUnit_pos) (Real.log_pos one_lt_two)
  r_pos := Nat.succ_pos _
  m_pos := giant_pos _
  groups_pos := giant_pos _
  slip_pos := Calendar.slipRound_pos slipSlope

instance [Running] [UIdx] : cal.Runs :=
  ⟨by simp only [cal, Running.freeze_false, Bool.false_eq_true, ↓reduceIte]⟩

lemma frozen_stop [Frozen] [UIdx] : cal.stop = some Y := by
  simp only [cal, Frozen.freeze_true, ↓reduceIte]

lemma cal_P [DeviceOK] : Ev (cal.P = Cal.Device.fw.P * Real.log 2) := by
  filter_upwards [DeviceOK.valid] with i hi
  dsimp only [cal, periodUnit]
  rw [max_eq_left hi.P_pos]

lemma cal_slip_pow : Ev (∀ᶠ y in atTop, cal.slip y ≤ y^2) :=
  .of_forall (Calendar.eventually_slipRound_le slipSlope)

section Std

section
omit [Device]

private lemma gg {n} (h : 0 < n) (k : n ≤ YY) : Std YY (giant n) := (std_giant h).mono k

private lemma sr : Std YY r := by
  unfold r m
  ustd [gg (n := 1120) (by decide) (by decide),
    gg (n := 1280) (by decide) (by decide), gg (n := 2000) (by decide) (by decide)]

private lemma st : Std YY t := by
  unfold t w δ α invHalf m Splan S
  ustd [sr, gg (n := 1000) (by decide) (by decide),
    gg (n := 1280) (by decide) (by decide), gg (n := 2000) (by decide) (by decide)]

end

variable [DeviceOK]

lemma std_slipSlope : Std YY slipSlope := by
  unfold slipSlope periodUnit
  ustd [std_bY.mono (by decide), DeviceOK.std_fw, st]

lemma std_cal : Std YY cal.thaw := by
  apply std_inj (fun c => (c.stop, c.b, c.P, c.r, c.m, c.groups, c.slip))
    (by rintro ⟨⟩ ⟨⟩; simp)
  dsimp only [Calendar.thaw, cal, periodUnit, groups, m]
  ustd [std_slipSlope, sr, std_bY.mono (by decide), DeviceOK.std_fw,
    gg (n := 1280) (by decide) (by decide), gg (n := 1380) (by decide) (by decide)]

lemma std_cal_running [Running] : Std YY cal :=
  std_cal.congr (.of_forall (by intro; rw [Calendar.thaw, ← cal.stop_none]))

lemma std_cal_level : Std YY cal.level := std_cal.map Calendar.level
lemma std_cal_base : Std YY cal.base := std_cal.map Calendar.base
lemma std_cal_h : Std YY cal.h := std_cal.map Calendar.h
lemma std_cal_H : Std YY cal.H := std_cal.map Calendar.H
lemma std_cal_divisions : Std YY cal.divisions := std_cal.map Calendar.divisions
lemma std_cal_M : Std YY cal.M := std_cal.map Calendar.M
lemma std_cal_P : Std YY cal.P := std_cal.map Calendar.P
lemma std_cal_b : Std YY cal.b := std_cal.map Calendar.b
lemma std_cal_r : Std YY cal.r := std_cal.map Calendar.r
lemma std_cal_stackAtoms : Std YY cal.stackAtoms := std_cal.map Calendar.stackAtoms
lemma std_cal_macroStacks : Std YY cal.macroStacks := std_cal.map Calendar.macroStacks
lemma std_cal_time : Std YY cal.time := std_cal.map Calendar.time

end Std

omit [Device] in
lemma atom_t_pos [UIdx] : 0 < t := by
  have hd : δ < 1 := by
    rw [δ, α, div_lt_one (by norm_num : (0 : ℝ) < 5)]
    exact inv_lt_of_inv_lt₀ (by norm_num)
      (lt_add_of_nonneg_of_lt (Nat.cast_nonneg _) (by norm_num))
  have hm : 1 / 3 < (m : ℝ) :=
    lt_of_lt_of_le (by norm_num) (Nat.one_le_cast.mpr (giant_pos _))
  have hs : 0.2 < (S : ℝ) :=
    lt_of_lt_of_le (by norm_num) (Nat.one_le_cast.mpr (Nat.succ_pos _))
  exact div_pos (mul_pos
    (div_pos (sub_pos.mpr hd) (sub_pos.mpr hm)) (sub_pos.mpr hs))
    (mul_pos (by norm_num) (Nat.cast_pos.mpr (Nat.succ_pos _)))

lemma slipSlope_pos [UIdx] : 0 < slipSlope :=
  div_pos (mul_pos atom_t_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr bY_pos)))
    (Nat.cast_pos.mpr periodUnit_pos)

lemma cal_slip_time [UIdx] (y) :
    cal.slip y * cal.P ∈ Set.Ioc (t * cal.L y) (t * cal.L y + cal.P) := by
  have h : t * cal.L y = slipSlope * y * cal.P := by
    rw [Calendar.L_eq, slipSlope_eq]
    dsimp only [cal]
    rw [mul_right_comm (_ / _) _ (_ * _), ← mul_assoc (_ / _),
      div_mul_cancel₀ _ (Nat.cast_pos.mpr periodUnit_pos).ne']
    simp only [mul_assoc]
  rw [h]
  exact Calendar.slipRound_mem slipSlope_pos.le cal.P_pos y

/-! ## Grid/calendar powers -/

lemma grid_radius : Ev (∀ y, grid.radius y = cal.h y ^ eR) := by
  filter_upwards [grid_edge_real] with i hi y using (cal.h_rpow_of_rate hi y).symm

lemma grid_width : Ev (∀ y, grid.width y = cal.h y ^ (1 - σT)) := by
  filter_upwards [grid_tile_real] with i hi y using (cal.h_rpow_of_rate hi y).symm

lemma grid_spacing : Ev (∀ y, grid.spacing y = cal.h y ^ (1 - σPitch)) := by
  filter_upwards [grid_pitch_real] with i hi y using (cal.h_rpow_of_rate hi y).symm

end Param

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
