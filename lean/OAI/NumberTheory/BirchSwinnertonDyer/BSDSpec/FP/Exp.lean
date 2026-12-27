module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP.AF.Constants
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Elementary functions under FP approximation

Exponential takes a unary bound on the real part (only from above).
Logarithm takes a positive lower bound exponential in unary.
Real sine and cosine need no extra parameters.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP

open scoped Real

variable {α : Type} [Code α] {f : α → ℝ} {z : α → ℂ} {b : α → ℕ}

lemma two_pow_le_exp (n : ℕ) : 2^n ≤ Real.exp n := by
  simpa [← Real.exp_nat_mul, one_add_one_eq_two] using
    (pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp 1) n)

lemma exp_neg_le_ulp (n : ℕ) : Real.exp (-n) ≤ ulp n := by
  rw [Real.exp_neg, ulp]
  exact inv_anti₀ (by positivity) (two_pow_le_exp n)

lemma ulp_le_exp_neg (n : ℕ) : ulp (n+n) ≤ Real.exp (-n) := by
  rw [ulp, ← inv_pow]
  simpa only [show (-(1/2) : ℝ) + 1 = 2⁻¹ by norm_num,
      ← Real.exp_nat_mul, show ((n+n : ℕ) : ℝ) * (-(1/2)) = -n by push_cast; ring] using
    pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp (-(1/2))) (n+n)

/-- exp(ix), for direct use with automation (without the side condition
of a general complex exponential). -/
def expI (x : ℝ) := Complex.exp (x * Complex.I)
/-- Replace the real part of the argument with the unary bound if it's exceeded. -/
def expClip (n : ℕ) (z : ℂ) := Complex.exp ⟨min n z.re, z.im⟩
def expClipR (n : ℕ) (x : ℝ) := Real.exp (min n x)
def logClip (n : ℕ) (x : ℝ) := Real.log (max (ulp n) x)

lemma expClip_eq {n : ℕ} {z : ℂ} (h : z.re ≤ n) : expClip n z = z.exp := by
  rw [expClip, min_eq_right h]
lemma expClipR_eq {n : ℕ} {x : ℝ} (h : x ≤ n) : expClipR n x = Real.exp x := by
  rw [expClipR, min_eq_right h]
lemma logClip_eq {n : ℕ} {x : ℝ} (h : ulp n ≤ x) : logClip n x = Real.log x := by
  rw [logClip, max_eq_right h]

namespace AF

private lemma expSmall (hz : AC z) (h : ∀ x, ‖z x‖ ≤ 1 / 2) :
    AC (fun x => Complex.exp (z x)) := by
  apply limit (g := fun x => ∑ i ∈ Finset.range (x.2 + 1), z x.1 ^ i / facZ i)
  · with_reducible_and_instances fun_prop
  · intro x n
    simp only [facZ, Int.cast_natCast]
    rw [norm_sub_rev]
    refine (Complex.exp_bound' ((div_le_self (norm_nonneg _) (by norm_cast; omega)).trans
      (h x))).trans ?_
    rw [← ulp_split n, ← mul_two]
    gcongr
    refine (div_le_self (by positivity) ?_).trans ?_
    · exact_mod_cast Nat.factorial_pos _
    · simpa [ulp] using pow_le_pow_left₀ (norm_nonneg _) (h x) (n+1)

/-- Unary cost in a bound for the argument is fine: shrink linearly
to the disk, then raise to a power. -/
private lemma expBounded (hz : AC z) (hb : F b) (h : ∀ x, ‖z x‖ ≤ b x) :
    AC (fun x => Complex.exp (z x)) := by
  let d (x) := 2 * b x + 1
  have hd : F d := by unfold d; with_reducible_and_instances fun_prop
  have dp (x) : 0 < d x := Nat.succ_pos _
  have he : AC (fun x => Complex.exp (z x / d x)) := by
    apply expSmall
    · with_reducible_and_instances fun_prop
    · intro x
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast dp x)]
      unfold d
      push_cast
      linarith [h x]
  exact (he.pow hd).congr (fun x => by
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast (dp x).ne')])

lemma expR (hf : AR f) (hb : F b) (h : ∀ x, f x ≤ b x) : AR (fun x => Real.exp (f x)) := by
  apply limit (g := fun x => Real.exp (max (-x.2) (f x.1)))
  · refine (expBounded (z := fun x => ↑(max (-x.2) (f x.1)))
      ?_ ((hb.comp .first).add F.second) ?_).re.congr ?_
    · with_reducible_and_instances fun_prop
    · intro x
      rw [Complex.norm_real, Real.norm_eq_abs, Nat.cast_add, abs_le]
      exact ⟨le_max_of_le_left (by linarith), max_le (by linarith) (by linarith [h x.1])⟩
    · simp [← Complex.ofReal_exp]
  · intro x n
    rcases le_total (-n : ℝ) (f x) with h | h
    · simpa [h] using (ulp_pos n).le
    · rw [max_eq_left h, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
      exact (sub_le_self _ (Real.exp_pos _).le).trans (exp_neg_le_ulp n)

open Filter in
@[fun_prop] lemma const_pi : AR (fun _ : α => π) := by
  let g (x : ℝ) := max 0 (min 5 x)
  have hg : AC (fun q : ℚ => Complex.exp (g q * Complex.I)) := by
    apply expBounded _ (.const 5)
    · intro q
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (le_max_left ..)]
      norm_num
      exact max_le (by norm_num) (min_le_left ..)
    · unfold g
      with_reducible_and_instances fun_prop
  have eq : Real.sin =ᶠ[nhds π] (fun x => Real.sin (g x)) := by
    filter_upwards [Ioo_mem_nhds Real.pi_pos (show π < 5 by linarith [Real.pi_le_four])]
    rintro x ⟨hl, hr⟩
    unfold g
    rw [min_eq_right hr.le, max_eq_right hl.le]
  exact simpleZero (hg.im.congr (fun q => Complex.exp_ofReal_mul_I_im (g q)))
    (eq.eq_of_nhds.symm.trans Real.sin_pi)
    ((Real.hasDerivAt_sin π).congr_of_eventuallyEq eq.symm) (by simp)

@[fun_prop] lemma trig (hf : AR f) : AC (fun x => expI (f x)) := by
  obtain ⟨u, hu, e⟩ := (show AR (fun x => f x / (2 * π)) from by
    with_reducible_and_instances fun_prop).approx
  let k x := round (u (x, 0))
  let r x := f x - k x * (2*π)
  have hr : AR r := by unfold r k; with_reducible_and_instances fun_prop
  refine (expBounded (hr.ofReal.mul const_I) (.const 12) ?_).congr ?_
  · intro x
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have a := (abs_sub_le (f x / (2 * π)) (u (x, 0)) (k x)).trans
      (add_le_add ((abs_sub_comm ..).trans_le (e x 0)) (abs_sub_round _))
    rw [div_sub' (by positivity), mul_comm (2*π), abs_div,
      abs_of_pos (show 0 < 2 * π by positivity),
      div_le_iff₀ (by positivity), ulp_zero] at a
    exact a.trans (by norm_num; linarith [Real.pi_le_four])
  · intro x
    unfold expI r
    push_cast
    rw [sub_mul, mul_assoc, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

@[fun_prop] lemma sin (hf : AR f) : AR (fun x => Real.sin (f x)) :=
  hf.trig.im.congr (fun _ => Complex.exp_ofReal_mul_I_im _)

@[fun_prop] lemma cos (hf : AR f) : AR (fun x => Real.cos (f x)) :=
  hf.trig.re.congr (fun _ => Complex.exp_ofReal_mul_I_re _)

lemma expC (hz : AC z) (hb : F b) (h : ∀ x, (z x).re ≤ b x) :
    AC (fun x => Complex.exp (z x)) := by
  apply ((hz.re.expR hb h).ofReal.mul hz.im.trig).congr
  intro x
  rw [expI, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

@[fun_prop] lemma clipExp (hz : AC z) (hb : F b) : AC (fun x => expClip (b x) (z x)) :=
  (mk ((natCast hb).minR hz.re) hz.im).expC hb (fun _ => min_le_left ..)

@[fun_prop] lemma clipExpR (hf : AR f) (hb : F b) : AR (fun x => expClipR (b x) (f x)) :=
  ((natCast hb).minR hf).expR hb (fun _ => min_le_left ..)

@[fun_prop] lemma expConst (c : ℂ) (hc : AC (fun _ : α => c)) :
    AC (fun _ : α => Complex.exp c) :=
  hc.expC (.const _) (fun _ => Nat.le_ceil c.re)

@[fun_prop] lemma expConstR (c : ℝ) (hc : AR (fun _ : α => c)) :
    AR (fun _ : α => Real.exp c) :=
  hc.expR (.const _) (fun _ => Nat.le_ceil c)

/-! ## Real logarithm -/

private lemma exp_gap {d : ℕ} {x y : ℝ} (hx : -d ≤ x) (h : x ≤ y) :
    (y - x) * ulp (d+d) ≤ Real.exp y - Real.exp x := by
  calc
    _ ≤ (y - x) * Real.exp x := mul_le_mul_of_nonneg_left
      ((ulp_le_exp_neg d).trans (Real.exp_le_exp.mpr hx)) (sub_nonneg.mpr h)
    _ ≤ (Real.exp (y-x)-1) * Real.exp x := mul_le_mul_of_nonneg_right
      (le_sub_iff_add_le.mpr (Real.add_one_le_exp _)) (Real.exp_pos _).le
    _ = _ := by rw [sub_mul, ← Real.exp_add, sub_add_cancel, one_mul]

lemma logPos (hf : AR f) (hb : F b) (h : ∀ x, ulp (b x) ≤ f x) :
    AR (fun x => Real.log (f x)) := by
  obtain ⟨d, hd, s⟩ := hf.size
  have eq (x) := Real.exp_log ((ulp_pos _).trans_le (h x))
  have bounds (x) : -b x ≤ Real.log (f x) ∧ Real.log (f x) ≤ d x := by
    rw [← Real.exp_le_exp, ← Real.exp_le_exp (x := Real.log _), eq]
    exact ⟨(exp_neg_le_ulp _).trans (h x),
      (le_abs_self _).trans ((s x).trans (two_pow_le_exp _))⟩
  refine bracket (g := fun x => expClipR (d x.1) x.2 - f x.1)
    (m := fun x => x.2 + (b x.1 + b x.1))
    (a := fun x => -(b x)) (b := fun x => d x) ?_ ?_ bounds ?_ ?_ ?_ ?_
  · with_reducible_and_instances fun_prop
  · with_reducible_and_instances fun_prop
  · with_reducible_and_instances fun_prop
  · with_reducible_and_instances fun_prop
  · dsimp only
    intro x n q hq h'
    have hq' : (q:ℝ) ≤ Real.log (f x) := by linarith [ulp_pos n]
    rw [expClipR_eq (hq'.trans (bounds x).2), ulp_add]
    rw [← neg_lt_neg_iff, neg_neg, neg_sub, ← eq]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) (ulp_pos _)) (exp_gap hq hq')
  · dsimp only
    intro x n q hq h'
    have hq' : Real.log (f x) ≤ q := by linarith [ulp_pos n]
    rw [expClipR_eq hq, ulp_add, ← eq]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) (ulp_pos _))
      (exp_gap (bounds x).1 hq')

lemma log (hf : AR f) (hb : F b) (h : ∀ x, ulp (b x) ≤ |f x|) :
    AR (fun x => Real.log (f x)) :=
  (hf.absR.logPos hb h).congr (fun _ => Real.log_abs _)

@[fun_prop] lemma clipLog (hf : AR f) (hb : F b) : AR (fun x => logClip (b x) (f x)) :=
  ((errorUnit hb).maxR hf).logPos hb (fun _ => le_max_left ..)

@[fun_prop] lemma logConst (c : ℝ) (hc : AR (fun _ : α => c)) :
    AR (fun _ : α => Real.log c) := by
  by_cases e : c = 0
  · rw [e, Real.log_zero]; exact .zero
  · obtain ⟨n, hn⟩ := exists_ulp_lt (abs_pos.mpr e)
    exact hc.log (.const n) (fun _ => hn.le)

@[fun_prop] lemma logExact (hf : FR f) : AR (fun x => Real.log (f x)) := by
  let g x := if f x = 0 then 1 else f x
  have hg : FR g := by unfold g; with_reducible_and_instances fun_prop
  obtain ⟨b, hb, h⟩ := hg.inv.size
  refine (hg.af.log hb ?_).congr ?_
  · intro x
    have : g x ≠ 0 := by by_cases e : f x = 0 <;> simp [g, e]
    simpa [ulp] using inv_anti₀ (norm_pos_iff.mpr (inv_ne_zero this)) (h x)
  · intro x
    by_cases e : f x = 0 <;> simp [g, e]

end AF

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.FP
