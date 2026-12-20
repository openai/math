module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Price

/-! Properties of the harmonic cap. -/

public section

namespace OAI.NumberTheory.BSD.RADCOM.Cones

variable {a b c d t u : ℝ}

lemma harm_inv (ha : 0 < a) (hc : 0 < c) : (harm a c)⁻¹ = a⁻¹ + c⁻¹ := by
  unfold harm
  field_simp
  ring

lemma cap_inv (ha : 0 < a) (hc : 0 < c) (t : ℝ) :
    (cap a c t)⁻¹ = (Real.exp t * a)⁻¹ + c⁻¹ :=
  harm_inv (mul_pos (Real.exp_pos _) ha) hc

lemma harm_mul (r a c : ℝ) : harm (r * a) (r * c) = r * harm a c := by
  by_cases hr : r = 0
  · simp [hr, harm]
  unfold harm
  rw [← mul_add, mul_div_assoc, mul_assoc r a,
    mul_div_mul_left _ _ hr, ← mul_div_assoc a]

lemma cap_mul (r a c t : ℝ) : cap (r * a) (r * c) t = r * cap a c t := by
  unfold cap
  rw [mul_left_comm, harm_mul]

@[gcongr]
lemma harm_mono (ha : 0 < a) (hc : 0 < c) (hab : a ≤ b) (hcd : c ≤ d) :
    harm a c ≤ harm b d := by
  have hb := ha.trans_le hab
  have hd := hc.trans_le hcd
  rw [← inv_le_inv₀ (harm_pos hb hd) (harm_pos ha hc), harm_inv ha hc, harm_inv hb hd]
  gcongr

@[gcongr]
lemma cap_mono (ha : 0 < a) (hc : 0 < c) (hab : a ≤ b) (hcd : c ≤ d) (htu : t ≤ u) :
    cap a c t ≤ cap b d u := by
  unfold cap
  gcongr

lemma cap_lt_left (ha : 0 < a) (hc : 0 < c) (t : ℝ) : cap a c t < Real.exp t * a :=
  harm_lt_left (mul_pos (Real.exp_pos _) ha) hc

lemma cap_lt_right (ha : 0 < a) (hc : 0 < c) (t : ℝ) : cap a c t < c :=
  harm_lt_right (mul_pos (Real.exp_pos _) ha) hc

lemma harm_self (a : ℝ) : harm a a = a/2 := by
  convert harm_mul a 1 1 using 1
  · simp
  · norm_num [harm, div_eq_mul_inv]

lemma half_min_le_harm (ha : 0 < a) (hc : 0 < c) : min a c / 2 ≤ harm a c := by
  rw [← harm_self]
  exact harm_mono (lt_min ha hc) (lt_min ha hc) (min_le_left ..) (min_le_right ..)

lemma half_min_le_cap (ha : 0 < a) (hc : 0 < c) (t : ℝ) :
    min (Real.exp t * a) c / 2 ≤ cap a c t :=
  half_min_le_harm (mul_pos (Real.exp_pos _) ha) hc

end OAI.NumberTheory.BSD.RADCOM.Cones
