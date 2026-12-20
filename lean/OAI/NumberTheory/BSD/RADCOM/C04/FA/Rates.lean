module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.DepthDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA

open Set MeasureTheory

/-- Clipping to [0,1]. -/
def clip01 (x : ℝ) : ℝ := min (max x 0) 1

/-- Mass fraction inside the box of thickness `h` and span `a` satisfying
`u + β y < t`. At `h = 0` use the limiting value. -/
def fraction (a h β t : ℝ) : ℝ :=
  if h = 0 then clip01 (t / (β*a))
  else (∫ u in 0..h, clip01 ((t-u) / (β*a))) / h

/-- Grid depth, for grid level k on a column of span a. -/
def pitch (k : ℕ) (a : ℝ) : ℝ := a / (2^k)^2

/-- Thickness t for the *outer* cone at depth d. -/
def roof (B : Box) (β d : ℝ) : Box := B.band.box (B.h + β * d)

/-- Cost allowance per unit rank for the colored box. -/
def boxRate (C : ℝ) (k : ℕ) (B : Box) (w : ℝ) : ℝ :=
  B.avgNu * (w + C * (k+1) * B.allowance)

/-- Cost allowance per unit rank of the column intersection
(outer approximant, over one color; also true uncolored after transfer). -/
def unaryRate (C : ℝ) (k : ℕ) (B : Box) (w a ht : ℝ) : ℝ :=
  boxRate C k B w + B.avgNu * (a * ht + C * a)

/-- At width w, linear rate relative to width B.mass. -/
def deal (B : Box) (w : ℝ) : ℝ := B.avgNu * (w - B.mass)

/-- Grid defect allowance per unit box rank, after subtracting deal. -/
def margin (C : ℝ) (k : ℕ) (B : Box) (a : ℝ) : ℝ :=
  B.avgNu * (C * k * pitch k a)

variable {k : ℕ} {a h β t : ℝ}

lemma clip01_mono : Monotone clip01 := fun _ _ h =>
  min_le_min (max_le_max h le_rfl) le_rfl

lemma clip01_nonneg (x : ℝ) : 0 ≤ clip01 x :=
  le_min (le_max_right ..) zero_le_one

lemma clip01_le_one (x : ℝ) : clip01 x ≤ 1 := min_le_right ..

lemma clip01_eq {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : clip01 x = x := by
  rw [clip01, max_eq_left hx, min_eq_left hx']

lemma continuous_clip01 : Continuous clip01 :=
  (continuous_id.max continuous_const).min continuous_const

lemma fraction_mul (a h β t : ℝ) :
    fraction a h β t * h = ∫ u in 0..h, clip01 ((t-u) / (β*a)) := by
  by_cases hh : h = 0
  · simp [hh]
  rw [fraction, ite_eq_right hh, div_mul_cancel₀ _ hh]

lemma fraction_bounds (ha : 0 < a) (hh : 0 ≤ h) (hβ : 0 < β) (t : ℝ) :
    clip01 ((t-h) / (β*a)) ≤ fraction a h β t ∧
    fraction a h β t ≤ clip01 (t / (β*a)) := by
  rcases hh.eq_or_lt with he|hp
  · simp [← he, fraction]
  have mul (x : ℝ) : x * h = ∫ _u in 0..h, x := by simp [mul_comm]
  have cont : Continuous (fun u => clip01 ((t-u) / (β*a))) :=
    continuous_clip01.comp ((continuous_const.sub continuous_id).div_const _)
  have mono : Monotone (fun x => clip01 (x / (β*a))) :=
    fun _ _ h => clip01_mono (div_le_div_of_nonneg_right h (mul_pos hβ ha).le)
  constructor <;> apply le_of_mul_le_mul_right _ hp <;> rw [fraction_mul, mul]
  · exact intervalIntegral.integral_mono_on hh intervalIntegrable_const
      (cont.intervalIntegrable ..) fun u hu => mono (sub_le_sub_left hu.2 t)
  · exact intervalIntegral.integral_mono_on hh (cont.intervalIntegrable ..)
      intervalIntegrable_const fun u hu => mono (sub_le_self t hu.1)

lemma pitch_pos (k : ℕ) (ha : 0 < a) : 0 < pitch k a := by
  unfold pitch; positivity

lemma pitch_lt (hk : 0 < k) (ha : 0 < a) : pitch k a < a :=
  div_lt_self ha (one_lt_pow₀ (one_lt_pow₀ one_lt_two hk.ne') two_ne_zero)

variable {B : Box} {C d : ℝ}

@[simp] lemma band_roof (B : Box) (β d : ℝ) : (roof B β d).band = B.band := rfl

lemma h_roof (B : Box) (hβ : 0 < β) (hd : 0 ≤ d) :
    (roof B β d).h = B.h + β * d :=
  Band.h_box_of_nonneg _ (by positivity)

lemma le_roof (B : Box) (hβ : 0 < β) (hd : 0 ≤ d) : B ≤ roof B β d :=
  ⟨le_rfl, by rw [h_roof B hβ hd]; exact le_add_of_nonneg_right (by positivity)⟩

lemma one_lt_log (B : Box) : 1 < Real.log (2 / B.ell) := by
  rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ B.ell_pos]
  calc _ < (3 : ℝ) * B.ell := mul_lt_mul_of_pos_right Real.exp_one_lt_three B.ell_pos
       _ < _ := by linarith [B.ell_le]

lemma boxRate_mono (k : ℕ) (B : Box) (w : ℝ) :
    Monotone (fun C => boxRate C k B w) := by
  have : 0 ≤ Real.log (2 / B.ell) := zero_le_one.trans (one_lt_log B).le
  intro _ _ h
  dsimp only [boxRate,Box.allowance]; gcongr

lemma boxRate_nonneg (hC : 0 ≤ C) (k : ℕ) (B : Box) {w : ℝ} (hw : 0 ≤ w) :
    0 ≤ boxRate C k B w :=
  le_trans (by simpa [boxRate] using mul_nonneg B.avgNu_pos.le hw)
    (boxRate_mono k B w hC)

end OAI.NumberTheory.BSD.RADCOM.C04.FA
