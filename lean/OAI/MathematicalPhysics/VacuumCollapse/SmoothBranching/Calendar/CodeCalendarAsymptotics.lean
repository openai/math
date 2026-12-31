module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarPlate
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Calendar asymptotics

See Va2, Vb2.2. Scale growth, year bounds and slow variation of the
year index in cycle number. Ordinary limits for a fixed calendar.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Calendar

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Topology

variable (c : Calendar)

/-! ## Year indices at infinity -/

lemma tendsto_yearOfMacro [c.Runs] : Tendsto c.yearOfMacro atTop atTop :=
  tendsto_atTop.2 fun y => (eventually_ge_atTop (c.startMacro (y + 1))).mono fun _ h =>
    le_of_lt ((c.le_yearOfMacro_iff (Nat.succ_pos _)).mpr h)

lemma tendsto_yearOfStack [c.Runs] : Tendsto c.yearOfStack atTop atTop :=
  tendsto_atTop.2 fun y => (eventually_ge_atTop (c.startStack (y + 1))).mono fun _ h =>
    le_of_lt ((c.le_yearOfStack_iff (Nat.succ_pos _)).mpr h)

lemma tendsto_yearOfCycle [c.Runs] : Tendsto c.yearOfCycle atTop atTop :=
  tendsto_atTop.2 fun y => (eventually_ge_atTop (c.start (y + 1))).mono fun _ h =>
    le_of_lt ((c.le_yearOfCycle_iff (Nat.succ_pos _)).mpr h)

lemma tendsto_year [c.Runs] : Tendsto c.year atTop atTop :=
  tendsto_atTop.2 fun y => (eventually_ge_atTop (c.startTime (y + 1))).mono fun _ h =>
    le_of_lt ((c.le_year_iff (Nat.succ_pos _)).mpr h)

lemma yearOfCycle_add_one_le (i) :
    c.yearOfCycle (i + 1) ≤ c.yearOfCycle i + 1 := by
  have := c.adj_label (i := i) (j := i + 1) (by
    rw [add_sub_cancel_left, abs_one]
    exact_mod_cast c.M_pos _)
  exact this.symm.yr_le

lemma tendsto_yearOfCycle_ratio [c.Runs] :
    Tendsto (fun i => (c.yearOfCycle (i + 1) + 1) / (c.yearOfCycle i + 1 : ℝ)) atTop (𝓝 1) := by
  have hp i : 0 < (c.yearOfCycle i + 1 : ℝ) := by positivity
  have h : Tendsto (fun i => 1 / (c.yearOfCycle i + 1 : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right atTop _
        (tendsto_natCast_atTop_atTop.comp c.tendsto_yearOfCycle)))
  have h' := h.const_add 1
  rw [add_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' ?_ ?_
  · exact fun i => (one_le_div (hp i)).mpr
      (add_le_add_left (Nat.cast_le.mpr (c.yearOfCycle_monotone (lt_add_one _).le)) _)
  · intro i
    beta_reduce
    rw [one_add_div (hp i).ne']
    apply div_le_div_of_nonneg_right _ (hp i).le
    exact_mod_cast Nat.add_le_add_right (c.yearOfCycle_add_one_le i) 1

/-! ## Wavelength -/

lemma level_add (y z) : c.level (y + z) = c.level y + c.level z := Nat.mul_add ..

lemma level_strictMono : StrictMono c.level :=
  fun _ _ h => Nat.mul_lt_mul_of_pos_left h c.b_pos

lemma tendsto_level : Tendsto c.level atTop atTop := c.level_strictMono.tendsto_atTop

lemma base_zero : c.base 0 = 1 := by rw [base_eq, level, Nat.mul_zero, pow_zero]

lemma base_add (y z) : c.base (y + z) = c.base y * c.base z := by
  rw [base_eq, base_eq, base_eq, level_add, pow_add]

lemma base_strictMono : StrictMono c.base := by
  intro y z h
  rw [base_eq, base_eq]
  exact Nat.pow_lt_pow_right (by decide) (c.level_strictMono h)

lemma one_lt_base {y} (hy : 0 < y) : 1 < c.base y :=
  c.base_zero.symm.trans_lt (c.base_strictMono hy)

lemma tendsto_base : Tendsto c.base atTop atTop := c.base_strictMono.tendsto_atTop

lemma tendsto_cast_base : Tendsto (fun y => (c.base y : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp c.tendsto_base

lemma H_zero : c.H 0 = 1 := by rw [H, base_zero, Nat.cast_one, one_pow]

lemma H_add (y z) : c.H (y + z) = c.H y * c.H z := by
  rw [H, H, H, base_add, Nat.cast_mul, mul_pow]

lemma H_strictMono : StrictMono c.H :=
  fun _ _ h => pow_lt_pow_left₀ (Nat.cast_lt.mpr (c.base_strictMono h)) (Nat.cast_nonneg _) (by decide)

lemma tendsto_H : Tendsto c.H atTop atTop :=
  (tendsto_pow_atTop (by decide : (256 : ℕ) ≠ 0)).comp c.tendsto_cast_base

lemma h_zero : c.h 0 = 1 := by rw [h, H_zero, inv_one]

lemma h_add (y z) : c.h (y + z) = c.h y * c.h z := by
  rw [h, h, h, H_add, mul_inv]

lemma h_pow (y) : c.h y = c.h 1 ^ y := by
  induction y with
  | zero => rw [pow_zero, h_zero]
  | succ y ih => rw [h_add, ih, pow_succ]

lemma h_strictAnti : StrictAnti c.h :=
  fun _ _ h => (inv_lt_inv₀ (c.H_pos _) (c.H_pos _)).mpr (c.H_strictMono h)

lemma h_lt_one {y} (h : 0 < y) : c.h y < 1 := (c.h_strictAnti h).trans_eq c.h_zero

lemma h_le_one (y) : c.h y ≤ 1 :=
  (c.h_strictAnti.antitone (Nat.zero_le _)).trans_eq c.h_zero

lemma tendsto_h : Tendsto c.h atTop (𝓝 0) := tendsto_inv_atTop_zero.comp c.tendsto_H

lemma tendsto_h_pos : Tendsto c.h atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨c.tendsto_h, Eventually.of_forall c.h_pos⟩

lemma L_add (y z) : c.L (y + z) = c.L y + c.L z := by
  rw [L_eq, L_eq, L_eq, Nat.cast_add, mul_add]

lemma log_h (y) : Real.log (c.h y) = -c.L y := Real.log_inv _

lemma tendsto_L : Tendsto c.L atTop atTop := Real.tendsto_log_atTop.comp c.tendsto_H

lemma tendsto_h_rpow_mul_pow {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun y => c.h y ^ a * (y : ℝ) ^ k) atTop (𝓝 0) := by
  have hlo := (c.h_pos 1).le
  refine (tendsto_pow_const_mul_const_pow_of_lt_one k (Real.rpow_nonneg hlo a)
    (Real.rpow_lt_one hlo (c.h_lt_one Nat.zero_lt_one) ha)).congr' ?_
  filter_upwards with y
  rw [mul_comm, c.h_pow y, Real.rpow_pow_comm hlo]

lemma tendsto_h_rpow_mul_add_one_pow {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun y => c.h y ^ a * (y + 1 : ℝ) ^ k) atTop (𝓝 0) := by
  have h := ((c.tendsto_h_rpow_mul_pow ha k).comp (tendsto_add_atTop_nat 1)).div_const (c.h 1 ^ a)
  rw [zero_div] at h
  apply h.congr'
  filter_upwards with y
  rw [Function.comp_apply, h_add, Real.mul_rpow (c.h_pos _).le (c.h_pos _).le,
    mul_right_comm, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (c.h_pos _) _).ne',
    Nat.cast_add, Nat.cast_one]

/-! ## Large powers -/

lemma eventually_pow_le_two_pow (k : ℕ) :
    ∀ᶠ y : ℕ in atTop, y ^ k ≤ 2 ^ y := by
  filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2)).eventually
    (ge_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with y hy
  have := (div_le_one (pow_pos zero_lt_two _)).mp hy
  exact_mod_cast this

lemma eventually_year_pow_le_base (k : ℕ) : ∀ᶠ y in atTop, y ^ k ≤ c.base y := by
  filter_upwards [eventually_pow_le_two_pow k] with y hy
  rw [base_eq]
  exact hy.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ c.b_pos))

lemma eventually_base_pow_le_divisions (k : ℕ) :
    ∀ᶠ y in atTop, c.base y ^ k ≤ c.divisions y := by
  filter_upwards [c.tendsto_level.eventually (eventually_ge_atTop k)] with y hy
  rw [base_eq, divisions_eq, ← pow_mul, pow_succ']
  exact Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (hy.trans (Nat.le_self_pow (by decide) _)))

lemma eventually_divisions_pow_le_M (k : ℕ) :
    ∀ᶠ y in atTop, c.divisions y ^ k ≤ c.M y := by
  filter_upwards [c.tendsto_level.eventually (eventually_pow_le_two_pow 4),
    c.tendsto_level.eventually (eventually_ge_atTop k)] with y hy hk
  rw [M_eq, divisions_eq, ← pow_mul]
  have h : c.level y ^ 3 * k ≤ c.base y := by
    rw [base_eq]
    exact (Nat.mul_le_mul_left _ hk).trans hy
  exact Nat.pow_le_pow_right (by decide) (h.trans (Nat.le_self_pow (by decide) _))

lemma eventually_divisions_le_M : ∀ᶠ y in atTop, c.divisions y ≤ c.M y := by
  simpa only [pow_one] using c.eventually_divisions_pow_le_M 1

lemma eventually_base_pow_le_M (k : ℕ) :
    ∀ᶠ y in atTop, c.base y ^ k ≤ c.M y := by
  filter_upwards [c.eventually_base_pow_le_divisions k, c.eventually_divisions_le_M]
    with _ h h'
  exact h.trans h'

lemma eventually_base_le_divisions : ∀ᶠ y in atTop, c.base y ≤ c.divisions y := by
  simpa only [pow_one] using c.eventually_base_pow_le_divisions 1

lemma tendsto_divisions : Tendsto c.divisions atTop atTop :=
  tendsto_atTop_mono' _ c.eventually_base_le_divisions c.tendsto_base

lemma tendsto_M : Tendsto c.M atTop atTop :=
  tendsto_atTop_mono' _ c.eventually_divisions_le_M c.tendsto_divisions

lemma tendsto_divisions_mul_h_rpow (a : ℝ) :
    Tendsto (fun y => (c.divisions y : ℝ) * c.h y ^ a) atTop atTop := by
  obtain ⟨k, hk⟩ := exists_nat_gt a
  refine tendsto_atTop_mono' _ ?_ c.tendsto_cast_base
  filter_upwards [c.eventually_base_pow_le_divisions (256 * k + 1)] with y hy
  have he : (c.base y : ℝ) * c.H y ^ k ≤ c.divisions y := by
    rw [H, ← pow_mul, ← pow_succ']
    exact_mod_cast hy
  have hw : c.h y ^ (k : ℝ) ≤ c.h y ^ a :=
    Real.rpow_le_rpow_of_exponent_ge (c.h_pos _) (c.h_le_one _) hk.le
  apply le_trans _ (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))
  rwa [Real.rpow_natCast, h, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos (c.H_pos _) _)]

lemma tendsto_M_mul_h_rpow (a : ℝ) :
    Tendsto (fun y => (c.M y : ℝ) * c.h y ^ a) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (c.tendsto_divisions_mul_h_rpow a)
  filter_upwards [c.eventually_divisions_le_M] with y hy
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hy) (Real.rpow_nonneg (c.h_pos y).le _)

lemma M_succ (y) : c.M (y + 1) = c.M y ^ (c.base 1 ^ 16) := by
  rw [M_eq, M_eq, base_add, mul_pow, pow_mul]

lemma M_pow_le_succ {k : ℕ} (hk : k ≤ 65536) (y) :
    c.M y ^ k ≤ c.M (y + 1) := by
  rw [M_succ]
  have hb : 2 ≤ c.base 1 := c.one_lt_base Nat.zero_lt_one
  exact Nat.pow_le_pow_right (c.M_pos _) (hk.trans (Nat.pow_le_pow_left hb 16))

lemma M_succ_le_yearMacros (y) : c.M (y + 1) ≤ c.yearMacros y :=
  (Nat.le_mul_of_pos_right _ (c.macroCycles_pos _)).trans
    ((Nat.le_add_left ..).trans (Nat.le_add_left (c.afterSend y) _))

lemma M_succ_le_yearCycles (y) : c.M (y + 1) ≤ c.yearCycles y :=
  (c.M_succ_le_yearMacros _).trans (Nat.le_mul_of_pos_right _ (c.macroCycles_pos _))

lemma start_nonneg (y) : 0 ≤ c.start y :=
  c.start_zero.symm.trans_le (c.start_strictMono.monotone (Nat.zero_le _))

lemma M_le_start {y} (hy : 0 < y) : (c.M y : ℤ) ≤ c.start y := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
  rw [start_succ]
  exact (Int.ofNat_le.mpr (c.M_succ_le_yearCycles _)).trans
    (le_add_of_nonneg_left (c.start_nonneg _))

lemma tendsto_cycle_mul_h_rpow [c.Runs] (a : ℝ) :
    Tendsto (fun i : ℤ => (i : ℝ) * c.h (c.yearOfCycle i) ^ a) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ ((c.tendsto_M_mul_h_rpow a).comp c.tendsto_yearOfCycle)
  filter_upwards [c.tendsto_yearOfCycle.eventually (eventually_gt_atTop 0)] with i hi
  rw [Function.comp_apply]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (c.h_pos _).le _)
  exact_mod_cast (c.M_le_start hi).trans (c.start_le hi)

/-! ## Interpolation phases

See Vb2.3. In the entire year `y`, `phase p j` tracks progress through
stage `j` (numbered here **from 0**, so `age` is stage 7).
-/

def phase (p : Plate) (j : ℕ) : ℝ :=
  min 1 (max 0 ((p.ix : ℝ) / c.divisions p.yr - j))

def age (p : Plate) : ℝ := c.phase p 7

/-- Interpolate through the age stage. -/
def interp (f : ℕ → ℝ) (p : Plate) : ℝ :=
  (1 - c.age p) * f p.yr + c.age p * f (p.yr + 1)

lemma phase_nonneg (p j) : 0 ≤ c.phase p j := le_min zero_le_one (le_max_left _ _)

lemma phase_le_one (p j) : c.phase p j ≤ 1 := min_le_left _ _

lemma phase_zero_iff {p j} : c.phase p j = 0 ↔ p.ix ≤ j * c.divisions p.yr := by
  rw [le_antisymm_iff, and_iff_left (c.phase_nonneg _ _)]
  simp only [phase, min_le_iff, not_le_of_gt zero_lt_one, false_or, max_le_iff, le_rfl, true_and]
  rw [sub_nonpos, div_le_iff₀ (Nat.cast_pos.mpr (c.divisions_pos _))]
  exact_mod_cast Iff.rfl

lemma phase_one_iff {p j} : c.phase p j = 1 ↔ (j + 1) * c.divisions p.yr ≤ p.ix := by
  rw [le_antisymm_iff, and_iff_right (c.phase_le_one _ _)]
  simp only [phase, le_min_iff, le_rfl, true_and, le_max_iff, not_le_of_gt zero_lt_one, false_or]
  rw [le_sub_iff_add_le', le_div_iff₀ (Nat.cast_pos.mpr (c.divisions_pos _))]
  exact_mod_cast Iff.rfl

lemma phase_order (p) {j k} (h : j < k) : c.phase p j = 1 ∨ c.phase p k = 0 := by
  rw [phase_one_iff, phase_zero_iff]
  exact (le_total _ _).imp_right fun h' => h'.trans (Nat.mul_le_mul_right _ h)

lemma phase_first (y j) : c.phase (first y) j = 0 := c.phase_zero_iff.mpr (Nat.zero_le _)

lemma phase_last (y) {j} (h : j < 8) : c.phase (c.last y) j = 1 :=
  c.phase_one_iff.mpr (Nat.mul_le_mul_right _ h)

lemma phase_gap {p} (hp : p.ix < c.finalPlate p.yr) (j) :
    |c.phase (c.next p) j - c.phase p j| ≤ (c.divisions p.yr : ℝ)⁻¹ := by
  rw [next, ite_eq_left hp, phase, phase]
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  rw [sub_sub_sub_cancel_right, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left,
    one_div, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]

lemma age_nonneg (p) : 0 ≤ c.age p := c.phase_nonneg _ _

lemma age_le_one (p) : c.age p ≤ 1 := c.phase_le_one _ _

lemma age_first (y) : c.age (first y) = 0 := c.phase_first _ _

lemma age_last (y) : c.age (c.last y) = 1 := c.phase_last _ (by decide)

lemma interp_first (f : ℕ → ℝ) (y) : c.interp f (first y) = f y := by
  rw [interp, age_first, sub_zero, one_mul, zero_mul, add_zero]
  rfl

lemma interp_last (f : ℕ → ℝ) (y) : c.interp f (c.last y) = f (y + 1) := by
  rw [interp, age_last, sub_self, zero_mul, one_mul, zero_add]
  rfl

lemma interp_gap {p} (hp : c.Valid p) (f) :
    |c.interp f (c.next p) - c.interp f p| ≤
      |f (p.yr + 1) - f p.yr| / c.divisions p.yr := by
  rcases Nat.lt_or_eq_of_le hp with h | h
  · have hy : (c.next p).yr = p.yr := by rw [next, ite_eq_left h]
    have e : c.interp f (c.next p) - c.interp f p =
        (f (p.yr + 1) - f p.yr) * (c.age (c.next p) - c.age p) := by
      rw [interp, interp, hy]
      ring
    rw [e, abs_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (c.phase_gap h 7) (abs_nonneg _)
  · rw [show p = c.last p.yr from Plate.ext rfl h, next_last, interp_last, interp_first,
      sub_self, abs_zero]
    exact div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Calendar
