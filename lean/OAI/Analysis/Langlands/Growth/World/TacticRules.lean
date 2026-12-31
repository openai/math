module

public import OAI.Analysis.Langlands.Growth.World
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.Tactic.Linarith

/-!
# Growth rules

Lemmas are phrased directly in the form interpreted by the tactic:

* Linear comparisons use `≤`, `<`, `Faint`, `Sep`, `Loose`, `Gap`. For conclusions, also `=`
  (generates two rules).
* Terms: `zro` or `0`, `plus`, `scale` (numeric multiplier); other expressions
  nested here are treated as atomic, even e.g. `add`.
* Atoms are compared syntactically. Use the canonical wrappers. Use `zro`
  (not `0`) for zero arguments.
-/

@[expose] public section

namespace OAI.Analysis.Langlands.Growth.World

variable (w : World)

def atom (x : w.K) := x
def one : w.K := 1
def add (x y : w.K) := x + y
def neg (x : w.K) := -x
def sub (x y : w.K) := x - y
def mag (x : w.K) := |x|
def mx (x y : w.K) := max x y
def mn (x y : w.K) := min x y
def mul (x y : w.K) := x * y
def inv (x : w.K) := x⁻¹
def div (x y : w.K) := x / y
def npow (x : w.K) (n : ℕ) := x ^ n
def ipow (x : w.K) (n : ℤ) := x ^ n

lemma oneRules : w.Sep 0 w.one ∧ w.Loose w.one 0 :=
  ⟨w.sep_one, (w.limited_cmp.mp limited_one).1⟩

lemma logOneRule : w.log w.one = 0 := w.log_one

/-! The sign implications in these linear rules are redundant, to help propagation. -/

lemma addRules (x y : w.K) :
    w.add x y = w.plus x y ∧
    (0 ≤ x → 0 ≤ y → 0 ≤ w.add x y) ∧
    (0 < x → 0 ≤ y → 0 < w.add x y) ∧
    (0 ≤ x → 0 < y → 0 < w.add x y) ∧
    (x ≤ 0 → y ≤ 0 → w.add x y ≤ 0) ∧
    (x < 0 → y ≤ 0 → w.add x y < 0) ∧
    (x ≤ 0 → y < 0 → w.add x y < 0) :=
  ⟨rfl, add_nonneg, add_pos_of_pos_of_nonneg, add_pos_of_nonneg_of_pos,
    add_nonpos, add_neg_of_neg_of_nonpos, add_neg_of_nonpos_of_neg⟩

lemma subRules (x y : w.K) :
    w.plus (w.sub x y) y = x ∧
    (y ≤ x → 0 ≤ w.sub x y) ∧ (y < x → 0 < w.sub x y) ∧
    (x ≤ y → w.sub x y ≤ 0) ∧ (x < y → w.sub x y < 0) :=
  ⟨sub_add_cancel x y, sub_nonneg.mpr, sub_pos.mpr, sub_nonpos.mpr, sub_neg.mpr⟩

lemma negRules (x : w.K) :
    w.plus (w.neg x) x = 0 ∧
    (x ≤ 0 → 0 ≤ w.neg x) ∧ (x < 0 → 0 < w.neg x) ∧
    (0 ≤ x → w.neg x ≤ 0) ∧ (0 < x → w.neg x < 0) :=
  ⟨neg_add_cancel x, neg_nonneg.mpr, neg_pos.mpr, neg_nonpos.mpr, neg_neg_of_pos⟩

lemma magRules (x : w.K) :
    0 ≤ w.mag x ∧ x ≤ w.mag x ∧ 0 ≤ w.plus x (w.mag x) ∧
    (0 ≤ x → w.mag x ≤ x) ∧
    (x ≤ 0 → w.plus x (w.mag x) ≤ 0) ∧
    (0 < x → 0 < w.mag x) ∧
    (x < 0 → 0 < w.mag x) ∧
    (0 ≤ x → x ≤ 0 → w.mag x ≤ 0) ∧
    (w.Gap 0 x → w.Gap 0 (w.mag x)) := by
  unfold mag plus
  exact ⟨abs_nonneg x, le_abs_self x, neg_le_iff_add_nonneg'.mp (neg_le_abs x),
    fun h => le_of_eq (abs_of_nonneg h),
    fun h => by rw [abs_of_nonpos h, add_neg_cancel],
    fun h => abs_pos.mpr h.ne', fun h => abs_pos.mpr h.ne,
    fun h g => by rw [le_antisymm g h, abs_zero],
    fun h => w.gap_loose h (w.loose_of_le (le_abs_self _))⟩

lemma mxRules (x y : w.K) :
    x ≤ w.mx x y ∧ y ≤ w.mx x y ∧
    (x ≤ y → w.mx x y ≤ y) ∧ (y ≤ x → w.mx x y ≤ x) :=
  ⟨le_max_left .., le_max_right .., fun h => max_le h le_rfl, max_le le_rfl⟩

lemma mnRules (x y : w.K) :
    w.mn x y ≤ x ∧ w.mn x y ≤ y ∧
    (y ≤ x → y ≤ w.mn x y) ∧ (x ≤ y → x ≤ w.mn x y) :=
  ⟨min_le_left .., min_le_right .., fun h => le_min h le_rfl, le_min le_rfl⟩

lemma mag_pos {x : w.K} : 0 < w.mag x ↔ x ≠ 0 := abs_pos
lemma mag_le_zero {x : w.K} : w.mag x ≤ 0 ↔ x = 0 := by rw [← not_lt, w.mag_pos, not_ne_iff]

lemma mulRules (x y : w.K) :
    (0 < w.mag (w.mul x y) →
      w.log (w.mul x y) = w.plus (w.log x) (w.log y) ∧
      0 < w.mag x ∧ 0 < w.mag y) ∧
    (0 < w.mag x → 0 < w.mag y → 0 < w.mag (w.mul x y)) ∧
    (0 ≤ x → 0 ≤ y → 0 ≤ w.mul x y) ∧
    (0 ≤ x → y ≤ 0 → w.mul x y ≤ 0) ∧
    (x ≤ 0 → 0 ≤ y → w.mul x y ≤ 0) ∧
    (x ≤ 0 → y ≤ 0 → 0 ≤ w.mul x y) := by
  simp only [w.mag_pos, mul]
  refine ⟨?_, mul_ne_zero, mul_nonneg, mul_nonpos_of_nonneg_of_nonpos,
    mul_nonpos_of_nonpos_of_nonneg, mul_nonneg_of_nonpos_of_nonpos⟩
  intro h
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp h
  exact ⟨w.log_mul hx hy, hx, hy⟩

lemma mag_lim {x : w.K} : w.Loose (w.mag x) 0 ↔ Limited x := by
  rw [w.loose_zero, mag, huge_abs, not_not]

lemma mulLimits (x y : w.K) :
    (w.Loose (w.mag x) 0 → w.Loose (w.mag y) 0 → w.Loose (w.mag (w.mul x y)) 0) ∧
    (w.Faint (w.mag x) 0 → w.Loose (w.mag y) 0 → w.Faint (w.mag (w.mul x y)) 0) ∧
    (w.Loose (w.mag x) 0 → w.Faint (w.mag y) 0 → w.Faint (w.mag (w.mul x y)) 0) := by
  simp only [w.mag_lim]
  simp only [mag, w.inf_mag]
  exact ⟨Limited.mul, Infinitesimal.mul_limited, Limited.mul_infinitesimal⟩

lemma squareRule (x : w.K) : 0 ≤ w.mul x x := mul_self_nonneg _

lemma invRules (x : w.K) :
    w.plus (w.log (w.inv x)) (w.log x) = 0 ∧
    (0 < w.mag (w.inv x) → 0 < w.mag x) ∧
    (0 < w.mag x → 0 < w.mag (w.inv x)) ∧
    (0 ≤ x → 0 ≤ w.inv x) ∧ (x ≤ 0 → w.inv x ≤ 0) := by
  simp [w.mag_pos, inv, plus, w.log_inv]

lemma divRules (x y : w.K) :
    (0 < w.mag (w.div x y) →
      w.plus (w.log (w.div x y)) (w.log y) = w.log x ∧
      0 < w.mag x ∧ 0 < w.mag y) ∧
    (0 < w.mag x → 0 < w.mag y → 0 < w.mag (w.div x y)) ∧
    (0 ≤ x → 0 ≤ y → 0 ≤ w.div x y) ∧
    (0 ≤ x → y ≤ 0 → w.div x y ≤ 0) ∧
    (x ≤ 0 → 0 ≤ y → w.div x y ≤ 0) ∧
    (x ≤ 0 → y ≤ 0 → 0 ≤ w.div x y) := by
  simp only [w.mag_pos, div, plus]
  refine ⟨?_, div_ne_zero, div_nonneg, div_nonpos_of_nonneg_of_nonpos,
    div_nonpos_of_nonpos_of_nonneg, div_nonneg_of_nonpos⟩
  intro h
  obtain ⟨hx, hy⟩ := div_ne_zero_iff.mp h
  exact ⟨by rw [← w.log_mul h hy, div_mul_cancel₀ _ hy], hx, hy⟩

lemma expRules (x : w.K) : 0 < w.exp x ∧ w.log (w.exp x) = x :=
  ⟨w.exp_pos x, w.log_exp x⟩

lemma sqrtRules (x : w.K) :
    0 ≤ w.sqrt x ∧
    (0 < x → 0 < w.sqrt x) ∧
    (0 < w.sqrt x → 0 < x) ∧
    (0 ≤ x → w.plus (w.log (w.sqrt x)) (w.log (w.sqrt x)) = w.log x) := by
  have pos : 0 < w.sqrt x ↔ 0 < x := by
    rw [lt_iff_le_and_ne, and_iff_right (w.sqrt_nonneg x), ne_comm, ← sq_pos_iff, w.sq_sqrt]
    simp
  refine ⟨w.sqrt_nonneg x, pos.mpr, pos.mp, fun h => ?_⟩
  have g := w.log_pow (w.sqrt x) 2
  rw [w.sq_sqrt, max_eq_left h] at g
  simpa [plus, two_mul] using g.symm

lemma floorRules (x : w.K) :
    w.floor x ≤ x ∧ x < w.plus (w.floor x) w.one := w.floor_bounds x

lemma ceilRules (x : w.K) :
    x ≤ w.ceil x ∧ w.ceil x < w.plus x w.one := w.ceil_bounds x

/-! ### Bridges

For the log of each atom, or more precisely each operand we ended up
taking a log of, relate the two. -/

lemma logZeroRule (x : w.K) : w.mag x ≤ 0 → w.log x = 0 := by
  rw [w.mag_le_zero]; rintro rfl; exact w.log_zero

lemma logZroRule : w.log w.zro = 0 := w.log_zero

lemma logMagRule (x : w.K) : w.log (w.mag x) = w.log x := by
  unfold mag
  by_cases hx : x = 0
  · simp [hx]
  exact w.exp_inj (by rw [w.exp_log (abs_ne_zero.mpr hx), w.exp_log hx, abs_abs])

lemma logNegRule (x : w.K) : w.log (w.neg x) = w.log x := by
  rw [← w.logMagRule, ← w.logMagRule x]
  simp [mag, neg]

lemma logActiveRule (x : w.K) :
    (0 < w.mag x → w.plus (w.log x) w.one ≤ w.mag x) ∧
    (w.one ≤ w.mag x → 0 ≤ w.log x) ∧
    (w.one < w.mag x → 0 < w.log x) := by
  unfold mag one
  refine ⟨fun h => w.log_tangent (abs_pos.mp h), fun h => ?_, fun h => ?_⟩
  · rw [← w.exp_le_exp, w.exp_zero, w.exp_log (abs_pos.mp (zero_lt_one.trans_le h))]
    exact h
  · rw [← w.exp_lt_exp, w.exp_zero, w.exp_log (abs_pos.mp (zero_lt_one.trans h))]
    exact h

lemma bridgeRule (x y : w.K) :
    0 < w.mag x →
      (w.mag x ≤ w.mag y → w.log x ≤ w.log y) ∧
      (w.mag x < w.mag y → w.log x < w.log y) := by
  unfold mag
  intro hx
  constructor <;> intro h
  · rw [← w.exp_le_exp, w.exp_log (abs_pos.mp hx), w.exp_log (abs_pos.mp (hx.trans_le h))]
    exact h
  · rw [← w.exp_lt_exp, w.exp_log (abs_pos.mp hx), w.exp_log (abs_pos.mp (hx.trans h))]
    exact h

/-! Let c be a large numeral. If x would have to be of much higher order
than y based on the logs, we can force the factor c outright in the
comparison of magnitudes. -/

lemma comparable (c : ℕ) (x y : w.K) (hx : 0 < w.mag x)
    (h : w.mag x ≤ w.scale c (w.mag y)) : 0 < w.mag y := by
  rw [w.mag_pos]
  rintro rfl
  simp only [scale, mag, abs_zero, smul_zero] at h
  exact hx.not_ge h

lemma bridgeGrowthRule (c : ℕ) (x y : w.K) (hx : 0 < w.mag x)
    (h : w.mag x ≤ w.scale c (w.mag y)) : w.Loose (w.log x) (w.log y) := by
  have hy := w.comparable c x y hx h
  rw [w.loose_log (w.mag_pos.mp hx) (w.mag_pos.mp hy), leO_iff]
  rw [scale, nsmul_eq_mul] at h
  exact ⟨_, h⟩

lemma logActiveGrowthRule (c : ℕ) (x : w.K) :
    w.Loose (w.scale c (w.log x)) (w.mag x) ∧
    (w.Gap 0 (w.mag x) → w.Gap 0 (w.log x)) ∧
    (w.Gap 0 (w.log x) → w.Gap 0 (w.mag x)) ∧
    (w.Sep 0 (w.mag x) → w.Loose 0 (w.log x)) ∧
    (0 < w.mag x → w.Loose 0 (w.log x) → w.Sep 0 (w.mag x)) := by
  refine ⟨?_, ?_, ?_,
    fun h => (w.inf_log (abs_pos.mp (w.sep_lt h))).mpr h,
    fun h => (w.inf_log (abs_pos.mp h)).mp⟩
  · rw [scale, nsmul_eq_mul]; exact w.loose_log_tangent x c
  · rw [mag, w.gap_zero, w.gap_zero, w.huge_log_bridge]; exact id
  · rw [mag, w.gap_zero, w.gap_zero, w.huge_log_bridge]; exact id

lemma bridgeContRule (x y : w.K) :
    (w.Sep 0 (w.mag x) → w.Faint (w.mag x) (w.mag y) → w.Faint (w.log x) (w.log y)) ∧
    (w.Gap 0 (w.mag x) → w.Loose (w.mag x) (w.mag y) → w.Faint (w.log x) (w.log y)) ∧
    (0 < w.mag y → w.Loose (w.mag y) 0 → w.Faint (w.log x) (w.log y) →
      w.Faint (w.mag x) (w.mag y)) :=
  ⟨w.faint_log_of_sep, w.faint_log_of_gap, fun h hy =>
    w.faint_of_log (abs_pos.mp h) (of_not_not (fun g => w.loose_zero.mp hy (huge_abs.mpr g)))⟩

lemma logActiveContRule (x : w.K) :
    (w.Faint w.one (w.mag x) → w.Faint 0 (w.log x)) ∧
    (w.Faint (w.log x) 0 → w.Faint (w.mag x) w.one) := by
  have s : w.Sep 0 |(1 : w.K)| := by rw [abs_one]; exact w.sep_one
  constructor
  · simpa only [one, mag, abs_one, w.log_one] using (w.faint_log_of_sep (y := x) s)
  · simpa only [one, mag, abs_one, w.log_one] using
      (w.faint_of_log (x := x) one_ne_zero limited_one)

/-! ### Inputs

Some conclusions here make use of other rules. -/

lemma notEqRules (x y : w.K) (h : ¬ x = y) (g : x ≤ y) : x < y := lt_of_le_of_ne g h
-- special case disequality from zero, using mag directly
lemma neZeroRules (x : w.K) (h : x ≠ 0) : 0 < w.mag x := abs_pos.mpr h
lemma zeroNeRules (x : w.K) (h : 0 ≠ x) : 0 < w.mag x := abs_pos.mpr h.symm

def Near (x y : w.K) := Infinitesimal (x - y)

lemma nearRules (x y : w.K) (h : w.Near x y) : w.Faint x y ∧ w.Faint y x :=
  ⟨w.faint_iff.mpr ⟨_, h, (sub_add_cancel ..).ge⟩,
   w.faint_iff.mpr ⟨y - x, by rw [← neg_sub x y]; exact h.neg, (sub_add_cancel ..).ge⟩⟩

lemma notNearRules (x y : w.K) (h : ¬ w.Near x y) (g : w.Faint x y) : w.Sep x y := by
  intro e
  apply h
  rcases le_total y x with xy|xy
  · rwa [Faint, max_eq_left (sub_nonneg.mpr xy)] at g
  · rw [Faint, max_eq_left (sub_nonneg.mpr xy)] at e
    rwa [Near, ← neg_sub y x, infinitesimal_neg]

lemma hugeRules (x : w.K) (h : Huge x) : w.Gap 0 x := w.gap_zero.mpr h
lemma notHugeRules (x : w.K) (h : ¬ Huge x) : w.Loose x 0 := w.loose_zero.mpr h

lemma limitedRules (x : w.K) (h : Limited x) : w.Loose (w.mag x) 0 :=
  (w.limited_cmp.mp h.abs).1

lemma notLimitedRules (x : w.K) (h : ¬ Limited x) : w.Gap 0 (w.mag x) :=
  w.gap_zero.mpr (huge_abs.mpr h)

lemma leORules (x y : w.K) (h : x ≼ₙ y) :
    (0 < w.mag x → 0 < w.mag y ∧ w.Loose (w.log x) (w.log y)) ∧
    (w.Loose 0 (w.log y) → w.Loose (w.log x) (w.log y)) := by
  simp only [w.mag_pos]
  by_cases hx : x = 0
  · subst x; rw [w.log_zero]
    exact ⟨fun h => (h rfl).elim, id⟩
  have hy : y ≠ 0 := by rintro rfl; exact hx (leO_zero.mp h)
  have l := (w.loose_log hx hy).mpr h
  exact ⟨fun _ => ⟨hy, l⟩, fun _ => l⟩

lemma ltORules (x y : w.K) (h : x ≺ₙ y) :
    0 < w.mag y ∧
    (0 < w.mag x → w.Gap (w.log x) (w.log y)) ∧
    (w.Gap 0 (w.log y) → w.Gap (w.log x) (w.log y)) := by
  simp only [w.mag_pos]
  have g (hx : x ≠ 0) := (w.gap_log hx h.ne_zero).mpr h
  refine ⟨h.ne_zero, g, fun e => ?_⟩
  by_cases hx : x = 0
  · rwa [hx, w.log_zero]
  · exact g hx

lemma triAdd (x y : w.K) : w.mag (w.add x y) ≤ w.plus (w.mag x) (w.mag y) :=
  abs_add_le _ _

lemma triSub (x y : w.K) : w.mag (w.sub x y) ≤ w.plus (w.mag x) (w.mag y) := by
  unfold mag World.sub plus
  simpa [sub_eq_add_neg] using abs_add_le x (-y)

lemma notLeORules (x y : w.K) (h : ¬ x ≼ₙ y) : y ≺ₙ x := not_leO.mp h
lemma notLtORules (x y : w.K) (h : ¬ x ≺ₙ y) : y ≼ₙ x := not_ltO.mp h

lemma infinitesimalRules (x : w.K) (h : Infinitesimal x) : w.Faint (w.mag x) 0 :=
  w.inf_mag.mpr h

lemma notInfinitesimalRules (x : w.K) (h : ¬ Infinitesimal x) : w.Sep 0 (w.mag x) :=
  w.inf_mag.not.mpr h

/-- Additive measure of power scale. Only used modulo limited terms. -/
noncomputable def height (x : w.K) : w.K := by
  classical
  exact if Limited x then 0 else w.log (w.log x)

lemma heightRules (x : w.K) :
    0 ≤ w.height x ∧
    (w.Gap 0 (w.log x) → w.height x = w.log (w.log x) ∧ w.Gap 0 (w.height x)) ∧
    (w.Gap 0 (w.height x) → w.Gap 0 (w.log x)) := by
  by_cases h : Limited x
  · rw [height, ite_eq_left h, w.gap_log_zero]
    exact ⟨le_rfl, fun g => (g h).elim, fun g => (lt_irrefl _ (w.gap_lt g)).elim⟩
  have g := w.gap_log_zero.mpr h
  have e := w.gap_log_zero.mpr (w.gap_zero.mp g).not_limited
  rw [height, ite_eq_right h]
  exact ⟨(w.gap_lt e).le, fun _ => ⟨rfl, e⟩, fun _ => g⟩

lemma heightModerate (s x : w.K) :
    Moderate s x ↔ w.Loose (w.height x) (w.height s) := by
  by_cases hx : Limited x
  · rw [height, ite_eq_left hx]
    exact iff_of_true hx.moderate (w.loose_of_le (w.heightRules s).1)
  have gx := w.gap_log_zero.mpr hx
  obtain ⟨ex, hx'⟩ := (w.heightRules x).2.1 gx
  by_cases hs : Limited s
  · rw [hs.moderate_iff, show w.height s = 0 by rw [height, ite_eq_left hs]]
    exact iff_of_false hx (fun h => h hx')
  have gs := w.gap_log_zero.mpr hs
  rw [ex, ((w.heightRules s).2.1 gs).1]
  exact w.moderate_log gx gs

lemma heightPowerGap (s x : w.K) :
    PowerGap s x ↔ w.Gap (w.height s) (w.height x) := by
  rw [← not_moderate, w.heightModerate, Loose, not_not]

lemma heightBridge (n : ℕ) (x y : w.K) (h : w.Gap (w.height x) (w.height y)) :
    w.Gap (w.scale n (w.log x)) (w.log y) := by
  rw [scale, nsmul_eq_mul, ← w.log_pow]
  have p := (w.heightPowerGap _ _).mpr h
  exact (w.ltORules _ _ (p n)).2.2 (w.gap_log_zero.mpr p.not_limited)

lemma moderateRules (s x : w.K) (h : Moderate s x) : w.Loose (w.height x) (w.height s) :=
  (w.heightModerate ..).mp h

lemma powerGapRules (s x : w.K) (h : PowerGap s x) : w.Gap (w.height s) (w.height x) :=
  (w.heightPowerGap ..).mp h

lemma notModerateRules (s x : w.K) (h : ¬ Moderate s x) : PowerGap s x := not_moderate.mp h
lemma notPowerGapRules (s x : w.K) (h : ¬ PowerGap s x) : Moderate s x := not_powerGap.mp h

lemma subpowerRules (s x : w.K) (h : Subpower s x) :
    w.Loose (w.height x) (w.height s) ∧
    (w.Gap 0 (w.log s) → w.Gap (w.height x) (w.height s)) :=
  ⟨w.moderateRules s x h.moderate, fun g =>
    w.powerGapRules _ _ ((subpower_iff_powerGap (w.gap_log_zero.mp g)).mp h)⟩

lemma notSubpowerRules (s x : w.K) (h : ¬ Subpower s x) : w.Gap 0 (w.log x) ∧ Moderate x s := by
  simpa [Subpower, w.gap_log_zero, not_powerGap] using h

lemma negligibleRules (s x : w.K) (h : Negligible s x) (hx : 0 < w.mag x) :
    PowerGap s (w.inv x) :=
  not_moderate.mp ((negligible_iff (abs_pos.mp hx)).mp h)

lemma notNegligibleRules (s x : w.K) (h : ¬ Negligible s x) :
    0 < w.mag x ∧ Moderate s (w.inv x) :=
  ⟨abs_pos.mpr (by rintro rfl; exact h negligible_zero), moderate_inv h⟩

/-!
### Small rational computations

Used for linearity in explicit scalar constants. Fractions need not be reduced.
-/

def nat (n : ℕ) : w.K := n
def sci (m : ℕ) (s : Bool) (e : ℕ) : w.K := OfScientific.ofScientific m s e

def Q (x : w.K) (n : ℤ) (d : ℕ) : Prop := 0 < d ∧ x = n / d

lemma qNat (n : ℕ) : w.Q (w.nat n) n 1 := by simp [Q, nat]
lemma qZero : w.Q w.zro 0 1 := by simp [Q, zro]
lemma qOne : w.Q w.one 1 1 := by simp [Q, one]

lemma qSciT (m e : ℕ) : w.Q (w.sci m true e) m (10 ^ e) := by
  refine ⟨pow_pos (by decide) _, ?_⟩
  simp [sci, Lean.Grind.LawfulOfScientific.ofScientific_def]

lemma qSciF (m e : ℕ) : w.Q (w.sci m false e) ((m * 10 ^ e : ℕ) : ℤ) 1 := by
  refine ⟨by decide, ?_⟩
  simp [sci, Lean.Grind.LawfulOfScientific.ofScientific_def]

lemma qNeg (x : w.K) (m : ℤ) (d : ℕ) (h : w.Q x m d) : w.Q (w.neg x) (-m) d :=
  ⟨h.1, by rw [neg, h.2, Int.cast_neg, neg_div]⟩

lemma qAdd (x y : w.K) (m n : ℤ) (d e : ℕ) (h : w.Q x m d) (g : w.Q y n e) :
    w.Q (w.add x y) (m * e + d * n) (d * e) := by
  refine ⟨Nat.mul_pos h.1 g.1, ?_⟩
  rw [add, h.2, g.2, div_add_div _ _ (Nat.cast_ne_zero.mpr h.1.ne')
      (Nat.cast_ne_zero.mpr g.1.ne')]
  push_cast
  rfl

lemma qSub (x y : w.K) (m n : ℤ) (d e : ℕ) (h : w.Q x m d) (g : w.Q y n e) :
    w.Q (w.sub x y) (m * e - d * n) (d * e) := by
  refine ⟨Nat.mul_pos h.1 g.1, ?_⟩
  rw [sub, h.2, g.2, div_sub_div _ _ (Nat.cast_ne_zero.mpr h.1.ne')
      (Nat.cast_ne_zero.mpr g.1.ne')]
  push_cast
  rfl

lemma qMul (x y : w.K) (m n : ℤ) (d e : ℕ) (h : w.Q x m d) (g : w.Q y n e) :
    w.Q (w.mul x y) (m * n) (d * e) := by
  refine ⟨Nat.mul_pos h.1 g.1, ?_⟩
  rw [mul, h.2, g.2, div_mul_div_comm, Int.cast_mul, Nat.cast_mul]

lemma qDiv (x y : w.K) (m n : ℤ) (d e : ℕ) (h : w.Q x m d) (g : w.Q (w.inv y) n e) :
    w.Q (w.div x y) (m * n) (d * e) := by
  rw [div, div_eq_mul_inv]
  exact w.qMul _ _ _ _ _ _ h g

lemma qEqZero (x : w.K) (d : ℕ) (h : w.Q x 0 d) : x = 0 := by simpa using h.2

lemma qInvZero (x : w.K) (d : ℕ) (h : w.Q x 0 d) : w.Q (w.inv x) 0 1 := by
  rw [w.qEqZero _ _ h, inv, inv_zero]
  exact w.qZero

lemma qInvPos (x : w.K) (m d : ℕ) (h : w.Q x ((m + 1 : ℕ):ℤ) d) :
    w.Q (w.inv x) d (m + 1) :=
  ⟨m.succ_pos, by rw [inv, h.2, inv_div]; push_cast; rfl⟩

lemma qInvNeg (x : w.K) (m d : ℕ) (h : w.Q x (-((m + 1 : ℕ):ℤ)) d) :
    w.Q (w.inv x) (-d) (m + 1) :=
  ⟨m.succ_pos, by rw [inv, h.2, inv_div]; push_cast; rw [div_neg, neg_div]⟩

def integerPow (m : ℤ) (k : ℕ) : ℤ :=
  let r := (m.natAbs ^ k : ℕ)
  if decide (m < 0) && k % 2 == 1 then -(r : ℤ) else r

lemma integerPow_eq (m : ℤ) (k : ℕ) : integerPow m k = m ^ k := by
  rcases lt_or_ge m 0 with h|h
  · simp [integerPow, h, abs_of_neg h]
    rcases Nat.even_or_odd k with g|g
    · simp [Nat.even_iff.mp g, g.neg_pow]
    · simp [Nat.odd_iff.mp g, g.neg_pow]
  · simp [integerPow, h.not_gt, abs_of_nonneg h]

lemma qPow (x : w.K) (m : ℤ) (d k : ℕ) (h : w.Q x m d) :
    w.Q (w.npow x k) (integerPow m k) (d ^ k) :=
  ⟨pow_pos h.1 _, by rw [integerPow_eq, npow, h.2, div_pow, Int.cast_pow, Nat.cast_pow]⟩

lemma qIPowPos (x : w.K) (k : ℕ) (m : ℤ) (d : ℕ) (h : w.Q (w.npow x k) m d) :
    w.Q (w.ipow x k) m d := by
  rw [ipow, zpow_natCast]
  exact h

lemma qIPowNeg (x : w.K) (k : ℕ) (m : ℤ) (d : ℕ) (h : w.Q (w.inv (w.npow x k)) m d) :
    w.Q (w.ipow x (-k)) m d := by
  rw [ipow, zpow_neg, zpow_natCast]
  exact h

/-! ### Scalar rules -/

lemma qPos (x : w.K) (m d : ℕ) (h : w.Q x ((m + 1 : ℕ):ℤ) d) : 0 < x := by
  rw [h.2, Int.cast_natCast]
  exact div_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) (Nat.cast_pos.mpr h.1)

lemma qNegLt (x : w.K) (m d : ℕ) (h : w.Q x (-((m + 1 : ℕ):ℤ)) d) : x < 0 := by
  rw [h.2, Int.cast_neg, Int.cast_natCast]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (Nat.cast_pos.mpr (Nat.succ_pos m)))
    (Nat.cast_pos.mpr h.1)

/-- Product equality, compiled according to whether `x` has explicit rational value. -/
def Times (x y z : w.K) : Prop := z = x * y

lemma timesRule (x y z : w.K) (h : w.Times x y z) : z = w.mul x y := h
lemma timesSelf (x : w.K) : w.Times x w.one x := (mul_one _).symm
lemma timesMulL (x y : w.K) : w.Times x y (w.mul x y) := rfl
lemma timesMulR (x y : w.K) : w.Times y x (w.mul x y) := mul_comm x y
lemma timesDiv (x y : w.K) : w.Times (w.inv y) x (w.div x y) :=
  (div_eq_mul_inv _ _).trans (mul_comm _ _)

lemma timesNonneg (x y z : w.K) (n d : ℕ) (q : w.Q x n d) (h : w.Times x y z) :
    w.scale d z = w.scale n y := by
  have hd : (d : w.K) ≠ 0 := Nat.cast_ne_zero.mpr q.1.ne'
  unfold Times at h
  unfold scale
  rw [nsmul_eq_mul, h, q.2, ← mul_assoc, mul_div_cancel₀ _ hd, Int.cast_natCast,
    nsmul_eq_mul]

lemma timesNeg (x y z : w.K) (n d : ℕ) (q : w.Q x (-n) d) (h : w.Times x y z) :
    w.plus (w.scale d z) (w.scale n y) = 0 := by
  have hd : (d : w.K) ≠ 0 := Nat.cast_ne_zero.mpr q.1.ne'
  unfold Times at h
  unfold plus scale
  rw [nsmul_eq_mul, h, q.2, ← mul_assoc, mul_div_cancel₀ _ hd, Int.cast_neg,
    Int.cast_natCast, neg_mul, nsmul_eq_mul, neg_add_cancel]

/-! ### Power rules

Use `PowZero` to package two cases involving vanishing base or exponent.
The compiler specializes these when the exponent has explicit rational value,
just as for the log identity. -/

def PowZero (x y z : w.K) : Prop :=
  (y = 0 → z = w.one) ∧ (y ≠ 0 → x = 0 → z = 0)

lemma powZ (x y z : w.K) (hy : y = 0) (h : w.PowZero x y z) : z = w.one :=
  h.1 hy

lemma powNZ (x y z : w.K) (hy : y ≠ 0) (h : w.PowZero x y z)
    (hz : 0 < w.mag z) : 0 < w.mag x :=
  w.mag_pos.mpr fun hx => w.mag_pos.mp hz (h.2 hy hx)

lemma powZeroRules (x y z : w.K) (h : w.PowZero x y z) :
    (w.mag y ≤ 0 → z = w.one) ∧
    (0 < w.mag y → 0 < w.mag z → 0 < w.mag x) :=
  ⟨fun hy => h.1 (w.mag_le_zero.mp hy), fun hy => w.powNZ x y z (w.mag_pos.mp hy) h⟩

lemma nzOfPos (y : w.K) (h : 0 < y) : y ≠ 0 := h.ne'
lemma nzOfNeg (y : w.K) (h : y < 0) : y ≠ 0 := h.ne

lemma rpow_nat (x : w.K) (n : ℕ) : w.rpow x n = x ^ n := by simpa using w.rpow_int x n

lemma qInteger (y : w.K) (k : ℤ) (d : ℕ) (q : w.Q y (k * d) d) : y = k := by
  rw [q.2, Int.cast_mul, Int.cast_natCast, mul_div_cancel_right₀]
  exact Nat.cast_ne_zero.mpr q.1.ne'

lemma qRPow (x y : w.K) (k : ℤ) (e : y = k) (m : ℤ) (d : ℕ) (q : w.Q (w.ipow x k) m d) :
    w.Q (w.rpow x y) m d := by rw [e, w.rpow_int]; exact q

lemma rpowCommon (x y : w.K) :
    (0 ≤ x → 0 ≤ w.rpow x y) ∧
    (0 < x → 0 < w.rpow x y) ∧
    w.PowZero x y (w.rpow x y) := by
  have pos (hx : 0 < x) : 0 < w.rpow x y := w.rpow_def y hx ▸ w.exp_pos _
  refine ⟨?_, pos, fun hy => hy ▸ w.rpow_zero x, fun hy hx => hx ▸ w.zero_rpow hy⟩
  intro hx
  rcases hx.eq_or_lt with hx|hx
  · subst x
    by_cases hy : y = 0
    · simp [hy, w.rpow_zero]
    · simp [w.zero_rpow hy]
  · exact (pos hx).le

lemma rpowLog (x y : w.K) (hx : 0 ≤ x) :
    w.Times y (w.log x) (w.log (w.rpow x y)) := by
  rcases hx.eq_or_lt with hx|hx
  · subst x
    by_cases hy : y = 0
    · simp [hy, Times, w.rpow_zero, w.log_one]
    · simp [w.zero_rpow hy, Times, w.log_zero]
  · rw [w.rpow_def y hx, w.log_exp]
    exact mul_comm _ _

def Full (y : w.K) := ∀ x, |w.rpow x y| = w.rpow |x| y

lemma fullInt (y : w.K) (k : ℤ) (e : y = k) : w.Full y :=
  fun x => by rw [e, w.rpow_int, w.rpow_int, abs_zpow]

lemma rpowFull (x y : w.K) (h : w.Full y) :
    w.Times y (w.log x) (w.log (w.rpow x y)) ∧
    (0 < w.mag x → 0 < w.mag (w.rpow x y)) := by
  have a (x : w.K) : w.log x = w.log |x| := (w.logMagRule x).symm
  rw [a x, a (w.rpow ..), mag, mag, h]
  exact ⟨w.rpowLog _ _ (abs_nonneg _), (w.rpowCommon _ _).2.1⟩

lemma rpowEven (x y : w.K) (n : ℤ) (e : y = n) (h : decide (n % 2=0) = true) :
    0 ≤ w.rpow x y := by
  rw [e, w.rpow_int]
  exact (Int.even_iff.mpr (of_decide_eq_true h)).zpow_nonneg x

lemma rpowOdd (x y : w.K) (n : ℤ) (e : y = n) (h : decide (n % 2=1) = true) (hx : x ≤ 0) :
    w.rpow x y ≤ 0 := by
  rw [e, w.rpow_int]
  exact (Int.odd_iff.mpr (of_decide_eq_true h)).zpow_nonpos hx

/-! Finite (dyadic) log bridges. -/

def ln2 : w.K := w.log 2

lemma exp_ln2 : w.exp w.ln2 = 2 :=
  (w.exp_log (by norm_num : (2 : w.K) ≠ 0)).trans (abs_of_pos (by norm_num))

lemma ln2Bounds :
    0 < w.ln2 ∧
    w.scale 9 w.one < w.scale 13 w.ln2 ∧
    w.scale 10 w.ln2 < w.scale 7 w.one := by
  unfold ln2
  refine ⟨by linarith [w.ln2_bounds.1], ?_⟩
  simpa [scale, one, nsmul_eq_mul] using w.ln2_bounds

lemma ln2Slope (x y : w.K) (d : ℕ) (q : w.Q y (2 * d) d) :
    (0 ≤ x →
      w.scale 9 x ≤ w.scale 13 (w.mul x (w.log y)) ∧
      w.scale 10 (w.mul x (w.log y)) ≤ w.scale 7 x) ∧
    (x ≤ 0 →
      w.scale 13 (w.mul x (w.log y)) ≤ w.scale 9 x ∧
      w.scale 7 x ≤ w.scale 10 (w.mul x (w.log y))) := by
  rw [w.qInteger y 2 d q]
  simp only [scale, nsmul_eq_mul, Nat.cast_ofNat, mul, Int.cast_ofNat]
  rw [mul_comm x (w.log 2), ← mul_assoc, ← mul_assoc 10]
  constructor
  · exact fun h => ⟨mul_le_mul_of_nonneg_right w.ln2_bounds.1.le h,
      mul_le_mul_of_nonneg_right w.ln2_bounds.2.le h⟩
  · exact fun h => ⟨mul_le_mul_of_nonpos_right w.ln2_bounds.1.le h,
      mul_le_mul_of_nonpos_right w.ln2_bounds.2.le h⟩

lemma exp_scale (n : ℕ) (x : w.K) : w.exp (w.scale n x) = w.exp x ^ n := by
  unfold scale
  induction n with
  | zero => simp [w.exp_zero]
  | succ n ih => rw [succ_nsmul, w.exp_add, ih, pow_succ]

lemma exp_offset (k : ℕ) (x : w.K) :
    w.exp (w.plus (w.scale k w.ln2) x) = 2 ^ k * w.exp x := by
  rw [plus, w.exp_add, w.exp_scale, w.exp_ln2]

private lemma exp_q (x : w.K) (n : ℤ) (d : ℕ) (q : w.Q x n d)
    (hn : decide (0 < n.natAbs) = true) (k : ℕ) :
    w.exp (w.scale k (w.log x)) = (n.natAbs : w.K) ^ k / (d : w.K) ^ k := by
  have nn : n ≠ 0 := Int.natAbs_pos.mp (of_decide_eq_true hn)
  have ne : x ≠ 0 := q.2 ▸ div_ne_zero
    (Int.cast_ne_zero.mpr nn) (Nat.cast_ne_zero.mpr q.1.ne')
  rw [w.exp_scale, w.exp_log ne, q.2, abs_div, abs_of_nonneg (Nat.cast_nonneg d : (0 : w.K) ≤ d),
    div_pow]
  simp

lemma logBracket (x : w.K) (n : ℤ) (d k a b : ℕ) (q : w.Q x n d)
    (hn : decide (0 < n.natAbs) = true)
    (ha : decide (2 ^ a * d ^ k ≤ n.natAbs ^ k) = true)
    (hb : decide (n.natAbs ^ k ≤ 2 ^ b * d ^ k) = true) :
    w.scale a w.ln2 ≤ w.scale k (w.log x) ∧ w.scale k (w.log x) ≤ w.scale b w.ln2 := by
  have hd := pow_pos (Nat.cast_pos (α := w.K) |>.mpr q.1) k
  constructor
  · rw [← w.exp_le_exp, w.exp_q _ _ _ q hn, le_div_iff₀ hd, w.exp_scale, w.exp_ln2]
    exact_mod_cast of_decide_eq_true ha
  · rw [← w.exp_le_exp, w.exp_q _ _ _ q hn, div_le_iff₀ hd, w.exp_scale, w.exp_ln2]
    exact_mod_cast of_decide_eq_true hb

lemma logBracketSmall (x : w.K) (n : ℤ) (d k a b : ℕ) (q : w.Q x n d)
    (hn : decide (0 < n.natAbs) = true)
    (ha : decide (2 ^ a * n.natAbs ^ k ≤ d ^ k) = true)
    (hb : decide (d ^ k ≤ 2 ^ b * n.natAbs ^ k) = true) :
    w.plus (w.scale a w.ln2) (w.scale k (w.log x)) ≤ 0 ∧
    0 ≤ w.plus (w.scale b w.ln2) (w.scale k (w.log x)) := by
  have hd := pow_pos (Nat.cast_pos (α := w.K) |>.mpr q.1) k
  constructor
  · rw [← w.exp_le_exp, w.exp_zero, w.exp_offset, w.exp_q _ _ _ q hn,
        ← mul_div_assoc, div_le_iff₀ hd, one_mul]
    exact_mod_cast of_decide_eq_true ha
  · rw [← w.exp_le_exp, w.exp_zero, w.exp_offset, w.exp_q _ _ _ q hn,
        ← mul_div_assoc, le_div_iff₀ hd, one_mul]
    exact_mod_cast of_decide_eq_true hb

lemma dyadicBridge (k m : ℕ) (e : decide (m = 2 ^ k) = true) (x y : w.K)
    (hx : 0 < w.mag x) :
    (w.mag x ≤ w.scale m (w.mag y) →
      w.log x ≤ w.plus (w.scale k w.ln2) (w.log y)) ∧
    (w.mag x < w.scale m (w.mag y) →
      w.log x < w.plus (w.scale k w.ln2) (w.log y)) := by
  have nx := w.mag_pos.mp hx
  have upper : |y| ≤ w.exp (w.log y) := by
    by_cases z : y = 0
    · simp [z, w.log_zero, w.exp_zero]
    exact (w.exp_log z).ge
  have g := mul_le_mul_of_nonneg_left upper (by norm_num : (0 : w.K) ≤ 2 ^ k)
  rw [of_decide_eq_true e]
  have s : w.scale (2 ^ k) (w.mag y) = 2 ^ k * |y| := by simp [mag, scale, nsmul_eq_mul]
  constructor
  · rw [s]
    intro h
    rw [← w.exp_le_exp, w.exp_offset, w.exp_log nx]
    exact le_trans h g
  · rw [s]
    intro h
    rw [← w.exp_lt_exp, w.exp_offset, w.exp_log nx]
    exact lt_of_lt_of_le h g

lemma dyadicTangent (k m n : ℕ)
    (e : decide (m = 2 ^ k) = true)
    (f : decide (n = m * k) = true)
    (x : w.K) (hx : 0 < w.log x) :
    w.scale m (w.plus (w.log x) w.one) ≤ w.plus (w.mag x) (w.scale n w.ln2) := by
  have nx : x ≠ 0 := by
    rintro rfl
    rw [w.log_zero] at hx
    exact lt_irrefl _ hx
  let t := w.log x - w.scale k w.ln2
  have h : (2 : w.K) ^ k * (t + 1) ≤ |x| := by
    refine (mul_le_mul_of_nonneg_left (w.tangent t) (by norm_num)).trans ?_
    rw [← w.exp_offset, show w.plus (w.scale k w.ln2) t = w.log x from add_sub_cancel ..,
      w.exp_log nx]
  unfold t scale at h
  rw [nsmul_eq_mul] at h
  rw [of_decide_eq_true f, of_decide_eq_true e]
  unfold scale plus one mag
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  linarith

lemma throughAdd (x y z : w.K) :
    w.mul (w.add x y) z = w.plus (w.mul x z) (w.mul y z) :=
  add_mul ..

lemma throughSub (x y z : w.K) :
    w.plus (w.mul (w.sub x y) z) (w.mul y z) = w.mul x z := by
  rw [mul, mul, mul, plus, ← add_mul, World.sub, sub_add_cancel]

lemma throughNeg (x z : w.K) : w.plus (w.mul (w.neg x) z) (w.mul x z) = 0 := by
  simp [plus, mul, neg]

lemma throughMulL (x y z : w.K) :
    w.Times x (w.mul y z) (w.mul (w.mul x y) z) :=
  mul_assoc ..

lemma throughMulR (x y z : w.K) :
    w.Times y (w.mul x z) (w.mul (w.mul x y) z) := by
  unfold Times mul
  rw [mul_comm x y, mul_assoc]

lemma throughDiv (x y z : w.K) :
    w.Times (w.inv y) (w.mul x z) (w.mul (w.div x y) z) := by
  unfold Times mul div inv
  rw [div_eq_mul_inv, mul_comm x, mul_assoc]

private lemma huge_mul_sep {x y : w.K} (hx : Huge x) (hy : w.Sep 0 y) :
    Huge (x * y) := by
  have pos := w.sep_lt hy
  have one : (1 : w.K) ≼ₙ y :=
    of_not_not fun g => hy ((w.faint_zero pos.le).mpr (not_leO.mp g))
  exact ⟨mul_pos hx.pos pos, by simpa using hx.one_ltO.mul_leO one pos.ne'⟩

private lemma sepSub {x y : w.K} (h : w.Sep x y) : w.Sep 0 (y - x) := by
  simpa [Sep, Faint] using h

lemma slope (x y z a b : w.K) (h : b - a = (y - x) * z) :
    (0 ≤ z → x ≤ y → a ≤ b) ∧
    (0 < z → x < y → a < b) ∧
    (w.Sep 0 z → w.Gap x y → w.Gap a b) ∧
    (w.Gap 0 z → w.Sep x y → w.Gap a b) ∧
    (0 ≤ z → w.Loose z 0 → w.Loose x y → w.Loose a b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hz g
    rw [← sub_nonneg, h]; exact mul_nonneg (sub_nonneg.mpr g) hz
  · intro hz g
    rw [← sub_pos, h]; exact mul_pos (sub_pos.mpr g) hz
  · intro hz g
    rw [Gap, h]; exact w.huge_mul_sep g hz
  · intro hz g
    rw [Gap, h, mul_comm]; exact w.huge_mul_sep (w.gap_zero.mp hz) (w.sepSub g)
  · intro hz sz g
    obtain ⟨m, hm⟩ := w.loose_iff.mp g
    obtain ⟨n, hn⟩ := w.loose_iff.mp sz
    rw [add_zero] at hn
    refine w.loose_iff.mpr ⟨m * n, ?_⟩
    have hab : a - b = (x - y) * z := by rw [← neg_sub, h, ← neg_mul, neg_sub]
    rw [← sub_le_iff_le_add, hab, Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr hm) hz).trans
      (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))

lemma slopeDiff (x y z a b : w.K) (pa : a = w.mul x z) (pb : b = w.mul y z) :
    b - a = (y - x) * z := by rw [pa, pb, sub_mul]; rfl
lemma slopeZero (z : w.K) : w.zro = w.mul w.zro z := (zero_mul z).symm
lemma slopeLeft (x y : w.K) : w.mul x y = w.mul y x := mul_comm ..
lemma slopeRight (x y : w.K) : w.mul x y = w.mul x y := rfl

lemma tangentSlope (k : ℕ) (x y : w.K) (hx : w.Loose x 0) (hy : w.Gap 0 y) :
    w.Loose (w.scale k (w.mul x (w.log y))) y := by
  have g := w.gap_zero.mp hy
  have ab := abs_of_pos g.pos
  have ly : 0 ≤ w.log y := (w.huge_log_bridge.mpr (by rwa [ab])).pos.le
  obtain ⟨m, hm⟩ := w.loose_iff.mp hx
  rw [add_zero] at hm
  have t := w.loose_log_tangent y (k * m)
  rw [Nat.cast_mul, mul_assoc, ab] at t
  rw [scale, nsmul_eq_mul]
  exact w.loose_trans (w.loose_of_le (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hm ly) (Nat.cast_nonneg k))) t

lemma stretch (k : ℕ) (z x y a b : w.K)
    (pa : a = w.mul x z) (pb : b = w.mul y z)
    (hz : 0 ≤ z)
    (h : 0 ≤ w.plus x (w.scale k y)) :
    0 ≤ w.plus a (w.scale k b) := by
  rw [plus, pa, pb, mul, mul, scale, nsmul_eq_mul, ← mul_assoc, ← add_mul]
  rw [plus, scale, nsmul_eq_mul] at h
  exact mul_nonneg h hz

end OAI.Analysis.Langlands.Growth.World

end
