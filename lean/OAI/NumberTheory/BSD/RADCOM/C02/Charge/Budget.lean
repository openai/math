module
public import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Card

/-!
# The budget estimate

An upper bound on excess cost per unit perturbation of the scores, including
the nuisance row cost. Only the covariance contributes at leading order.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Charge.Budget
open Real

private def rem (b : ℝ) := b ^ 2 * exp b

private lemma rn (b : ℝ) : 0 ≤ rem b := mul_nonneg (sq_nonneg _) (exp_pos _).le

private lemma rem_aux (x : ℝ) : exp x - (1 + x) ≤ x ^ 2 * exp |x| := by
  have hi : exp x - 1 ≤ x * exp x := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
    rw [← exp_add, neg_add_cancel, exp_zero] at h
    linarith
  refine (show exp x - (1 + x) ≤ x * (exp x - 1) by linarith).trans ?_
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hi hx
  calc
    _ ≤ x * x := mul_le_mul_of_nonpos_left (by linarith [add_one_le_exp x]) hx
    _ ≤ _ := by rw [← sq]; exact le_mul_of_one_le_right (sq_nonneg _) (one_le_exp (abs_nonneg x))

section
variable {q r f z Z w b : ℝ}

private lemma rem_le (hq : 0 ≤ q) (hq' : q ≤ 1) (hz : |z| ≤ Z) :
    exp (q * z) - (1 + q * z) ≤ q ^ 2 * rem Z := by
  apply (rem_aux _).trans
  rw [mul_pow, ← sq_abs z, mul_assoc, abs_mul, abs_of_nonneg hq, rem]
  refine mul_le_mul_of_nonneg_left (mul_le_mul (by gcongr) (exp_le_exp.mpr ?_)
    (exp_pos _).le (sq_nonneg _)) (sq_nonneg _)
  exact (mul_le_of_le_one_left (abs_nonneg _) hq').trans hz

/-- Excess constant for scores bounded by Z and perturbations bounded by b. -/
public def loss (Z b : ℝ) := rem b + rem (2 * Z) * b

public lemma loss_nonneg (Z : ℝ) (hb : 0 ≤ b) : 0 ≤ loss Z b :=
  add_nonneg (rn _) (mul_nonneg (rn _) hb)

private lemma entry (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : q ^ 2 ≤ r) (hr' : r ≤ 1)
    (hf : 0 ≤ f) (hz : |z| ≤ Z) (hw : |w| ≤ b) :
    exp (q * Z) * (exp (q * z + r * w) -
      exp (r * (q * f + r * loss Z b)) * exp (q * z))
    ≤ r * ((1 + q * Z) * w + q * (z * w) - q * f) := by
  have r0 := (sq_nonneg q).trans hr
  have b0 := (abs_nonneg w).trans hw
  let K := q * f + r * loss Z b
  let D := q * f + r * (rem (2 * Z) * b)
  have h1 : exp (r * w) - exp (r * K) ≤ r * (w - D) := by
    have hk := add_one_le_exp (r * K)
    unfold K loss at *
    unfold D
    linarith only [hk, rem_le r0 hr' hw]
  let y := q * (Z + z)
  have h2 : D ≤ exp y * D :=
    le_mul_of_one_le_left
      (add_nonneg (mul_nonneg hq hf) (mul_nonneg r0 (mul_nonneg (rn _) b0)))
      (one_le_exp (mul_nonneg hq (by linarith [(abs_le.mp hz).1])))
  have h3 : (exp y - (1 + y)) * w ≤ r * rem (2 * Z) * b := by
    have lo : 0 ≤ exp y - (1 + y) := by linarith only [add_one_le_exp y]
    have hz' : |Z + z| ≤ 2 * Z := abs_le.mpr (by obtain ⟨_, _⟩ := abs_le.mp hz; constructor <;> linarith)
    exact (mul_le_mul_of_nonneg_left ((le_abs_self w).trans hw) lo).trans
      (mul_le_mul_of_nonneg_right ((rem_le hq hq' hz').trans
        (mul_le_mul_of_nonneg_right hr (rn _))) b0)
  rw [exp_add, mul_comm (exp (r * _)), ← mul_sub (exp (q * z)), ← mul_assoc,
    ← exp_add, ← mul_add]
  apply (mul_le_mul_of_nonneg_left h1 (exp_pos y).le).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ r0
  unfold D y at *
  linarith only [h2, h3]

end

variable {I : Type} [Fintype I] [Nonempty I] {z w : I → ℝ} {f Z b q r : ℝ}

private lemma diff (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : q ^ 2 ≤ r) (hr' : r ≤ 1)
    (hf : 0 ≤ f) (hz : ∀ i, |z i| ≤ Z) (hw : ∀ i, |w i| ≤ b)
    (zero : ∑ i, w i = 0) (fee : ∑ i, z i * w i ≤ Fintype.card I * f) :
    log (∑ i, exp (q * z i + r * w i)) ≤
      r * (q * f + r * loss Z b) + log (∑ i, exp (q * z i)) := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => entry hq hq' hr hr' hf (hz i) (hw i))
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, zero, mul_zero,
    zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  apply (log_le_iff_le_exp (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty)).mpr
  rw [exp_add, exp_log (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty), ← sub_nonpos]
  apply (mul_le_mul_iff_right₀ (exp_pos (q * Z))).mp
  rw [mul_zero]
  refine h.trans (mul_nonpos_of_nonneg_of_nonpos ((sq_nonneg _).trans hr) ?_)
  linarith only [mul_le_mul_of_nonneg_left fee hq]

public theorem upper {U s J L c : ℝ} (hu : 0 < U) (hs : 0 < s) (hs' : s ≤ 1)
    (hj : 1 ≤ J) (hl : J ^ 2 ≤ L) (hc : 0 ≤ c) (hf : 0 ≤ f)
    (hz : ∀ i, |z i| ≤ Z) (hw : ∀ i, |w i| ≤ b)
    (zero : ∑ i, w i = 0) (fee : ∑ i, z i * w i ≤ Fintype.card I * f) :
    let H := U / s * L * J
    let a := fun i => U / s * L * z i
    let budget := U / J * (f + (loss Z b + c) / √J)
    ∃ u : ℝ, 1 ≤ u ∧
      lse H (fun i => a i + u * (U * w i)) - lse H a + U / s * c ≤ u * budget := by
  intro H a budget
  let u := L / (s * √J)
  let q := 1 / J
  let r := 1 / (J * √J)
  have jp := zero_lt_one.trans_le hj
  have lp := (sq_pos_of_pos jp).trans_le hl
  have hp : 0 < H := by unfold H; positivity
  have sj : √J ≤ J := sqrt_le_iff.mpr ⟨jp.le, by nlinarith⟩
  refine ⟨u, (le_div_iff₀ (by positivity)).mpr ?_, ?_⟩
  · rw [one_mul]
    exact (mul_le_of_le_one_left (sqrt_nonneg J) hs').trans
      (sj.trans ((show J ≤ J ^ 2 by nlinarith).trans hl))
  have an i : a i / H = q * z i := by
    unfold a H q
    field_simp
  have wn i : u * (U * w i) / H = r * w i := by
    unfold u H r
    field_simp
  have hq : 0 ≤ q := by unfold q; positivity
  have hr : q ^ 2 ≤ r := by
    unfold q r
    rw [div_pow, one_pow, sq]
    gcongr
  have dh := diff hq ((div_le_one jp).mpr hj) hr
    ((div_le_one (by positivity)).mpr (one_le_mul_of_one_le_of_one_le hj (one_le_sqrt.mpr hj)))
    hf hz hw zero fee
  have bet : H * (r * (q * f + r * loss Z b)) + L / J ^ 2 * (U / s * c) = u * budget := by
    unfold H r q u budget
    field_simp
    rw [sq_sqrt jp.le]
    ring
  simp only [lse, add_div, an, wn]
  rw [← bet, ← mul_sub]
  exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr dh) hp.le)
    (le_mul_of_one_le_left (by positivity) ((one_le_div (by positivity)).mpr hl))

public theorem lower {d s U : ℝ} (hd : 0 < d) (hs : 0 ≤ s) (hu : 0 ≤ U)
    (sign : ∀ q : ℝ, 0 ≤ q → 0 ≤ ∑ i, exp (q * z i) * w i) :
    lse d (fun i => s * z i) ≤ lse d (fun i => s * z i + U * w i) := by
  apply mul_le_mul_of_nonneg_left _ hd.le
  apply log_le_log (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty)
  apply sub_nonneg.mp
  refine (mul_nonneg (div_nonneg hu hd.le) (sign (s / d) (div_nonneg hs hd.le))).trans ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [add_div, exp_add, mul_div_right_comm, mul_div_right_comm U, mul_left_comm (U / d)]
  linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (U / d * w i))
    (exp_pos (s / d * z i)).le]

end OAI.NumberTheory.BSD.RADCOM.Charge.Budget
