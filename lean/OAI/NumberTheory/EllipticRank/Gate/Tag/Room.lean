module
public import OAI.NumberTheory.EllipticRank.Gate.Tag.Start

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open ANG Real

namespace Stage
variable (t : Stage)

/-- Width slack. -/
def room (b : ℝ) (i : t.Row) := (t.N : ℝ)^10/4 + i.val*(t.N:ℝ)^8 + b

/-- Band trim slack. -/
def tagTrim (i : t.Row) := t.s^5/4 + i.val*t.s^6

lemma room_start (i) : (t.N : ℝ)^10/4 ≤ t.room 0 i := by
  simp [room]; positivity

lemma room_end {b} (h : b ≤ 1) (i) : t.room b i ≤ (t.N : ℝ)^10 := by
  have h1 : (1:ℝ) ≤ (t.N:ℝ)^10/4 := by gpay t
  have h2 : (i.val:ℝ)*(t.N:ℝ)^8 ≤ (t.N:ℝ)^10/4 := by gpay t [i.isLt]
  unfold room
  linarith only [h,h1,h2]

lemma tagTrim_start (i) : t.s^5/4 ≤ t.tagTrim i := by
  simp [tagTrim]; positivity

lemma tagTrim_end (i) : t.tagTrim i ≤ t.s^5 := by
  gpay t [i.isLt] unfold [tagTrim]

lemma tagTrim_skip {i j : t.Row} (h : i.val < j.val) : t.tagTrim i + t.s^6 ≤ t.tagTrim j := by
  have h : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
  unfold tagTrim
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ t.s^6 by positivity)]

lemma room_step (b) (i) : t.room (b+t.eps^16) i = t.room b i + t.eps^16 := by
  unfold room; ring

/-- Earlier-row width contribution with enlargement still fits
after small increment. -/
lemma room_skip (b z) {i j : t.Row} (h : i.val < j.val) :
    exp (z + t.room b j) + exp (z + t.room b i + (t.N:ℝ)^6) ≤
      exp (z + t.room (b+t.eps^16) j) := by
  rw [room_step,← add_assoc, Real.exp_add (y := t.eps^16)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le)
  rw [add_comm (t.eps^16),mul_add,mul_one]
  apply add_le_add le_rfl
  rw [← Real.exp_log (pow_pos t.eps_pos 16),← exp_add, exp_le_exp]
  have l : log (t.eps^16)⁻¹ ≤ (t.N:ℝ)^8 - (t.N:ℝ)^6 := by
    have h1 : (t.N:ℝ)^6 ≤ (t.N:ℝ)^8/2 := by gpay t
    have h2 : log (t.eps^16)⁻¹ ≤ (t.N:ℝ)^8/2 := by
      rw [← inv_pow, log_pow]
      gpay both t [t.eps_N]
    linarith only [h1,h2]
  have h : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
  rw [Real.log_inv] at l
  unfold room
  linarith only [l,mul_le_mul_of_nonneg_right h (show 0 ≤ (t.N:ℝ)^8 by positivity)]

end Stage

namespace Theater.Item
variable {t : Theater} (A : t.Item)

lemma unpack {z : ℤ} (a) (h : |(z : ℝ)| ≤ exp (A.sku.width a + (t.N:ℝ)^10)) :
    (z : t.R).valMinAbs = z := by
  have l : Real.log 2 + (t.N:ℝ)^10 < (t.n:ℝ)*(t.N:ℝ)⁻¹^100 := by
    have h1 : log 2 ≤ (t.N:ℝ)^10 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num; gpay t)
    have h2 : 2*(t.N:ℝ)^10 < (t.n:ℝ)*(t.N:ℝ)⁻¹^100 := by gpay t
    linarith only [h1,h2]
  have w : A.sku.width a + (t.N:ℝ)^10 + Real.log 2 < t.k * Real.log 2 := by
    have e := A.width a
    rw [mul_sub,Dial.width,mul_div_cancel₀ _ t.n_pos.ne'] at e
    linarith only [e,l]
  have e := exp_lt_exp.mpr w
  rw [exp_nat_mul,exp_add (y := Real.log 2), Real.exp_log (by norm_num)] at e
  have v := (mul_le_mul_of_nonneg_right h (by norm_num)).trans_lt e
  have v' : |z| * 2 < ((2^t.k:ℕ):ℤ) := by exact_mod_cast v
  rw [← abs_of_pos (show (0:ℤ) < 2 by decide)] at v'
  rw [← abs_mul] at v'
  exact (ZMod.valMinAbs_spec ..).mpr ⟨rfl,(abs_lt.mp v').1,(abs_lt.mp v').2.le⟩
