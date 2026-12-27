module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.First


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment

open Filter
open scoped Topology Real Complex

namespace Large

open MeasureTheory

variable (t : Setup)

def dress (w : ℂ) := cexp (w * scale t.N) * Complex.Gamma (1+w)

lemma dress_ne {w : ℂ} (hw : -1 < w.re) : dress t w ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))

lemma dress_diff {w : ℂ} (hw : -1 < w.re) : DifferentiableAt ℂ (dress t) w :=
  .mul (by fun_prop) ((gamma_diff (by simp; linarith)).comp _ (by fun_prop))

def back (w : ℂ) : ℂ :=
  t.globe.root * (dress t (-w) * (dress t w)⁻¹)

def body (w z : ℂ) :=
  (dress t w)⁻¹ * t.globe.compL (w+z) * cexp (z^2)

def half (w : ℂ) : ℂ := scan 2 (pole 0 (body t w))

lemma body_float (w : ℂ) : FloatOn (-2) 2 (body t w) where
  diff _ _ _ := by unfold body; fun_prop
  tab := by
    obtain ⟨C, h⟩ := t.globe.compL_bounded (|w.re|+2) (by positivity)
    refine ⟨‖(dress t w)⁻¹‖ + C + 5, fun z lo hi => ?_⟩
    have b : Tab (t.globe.compL (w+z)) C :=
      (h _ ((abs_add_le ..).trans (add_le_add le_rfl (abs_le.mpr ⟨lo, hi⟩)))).trans (le_fee _)
    refine (((tab_self _).mul b).mul (tab_exp _)).mono ?_
    rw [sq, Complex.mul_re]
    nlinarith [wind_le z.im, sq_nonneg (|z.im|-1), sq_abs z.im]

variable {w : ℂ}

lemma reflect (hw : |w.re| ≤ 1/4) :
    t.globe.std w = half t w + back t w * half t (-w) := by
  have v := abs_le.mp hw
  have a : scan (-2) (pole 0 (body t w)) = -back t w * half t (-w) := by
    apply ((body_float t w).line_pole le_rfl (by norm_num) (by norm_num)).unique
    refine ((((body_float t (-w)).line_pole (by norm_num) le_rfl
      (by norm_num)).reflect).scale _).congr ?_
    intro z _
    rw [pole, pole, body, body, back, neg_sq,
      t.globe_root, show w+z = -(-w + -z) by ring, t.compL_neg]
    have ne := dress_ne t (w := -w) (by simp; linarith)
    rw [pow_one, pow_one, div_neg]
    field_simp
  have e := (body_float t w).cross (by norm_num) (by norm_num) (Or.inl (rfl : 0 = _))
  rw [a, neg_mul, sub_neg_eq_add, _root_.ite_eq_left rfl] at e
  rw [half, e]
  simp only [add_zero, zero_pow (by decide : 2 ≠ 0), Complex.exp_zero, mul_one, mul_inv_rev,
    Setup.globe_N, body, dress, Globe.std, neg_mul, Complex.exp_neg]
  ring

/-! ## Uniform Stirling bounds -/

def pay (w : ℂ) : ℝ :=
  w.re * scale t.N + (1/2+w.re) * wind w.im - π/2 * |w.im|

lemma dress_tab (R : ℝ) : ∃ C, ∀ (t : Setup) (w : ℂ), -1/4 ≤ w.re → w.re ≤ R →
    Tab (dress t w) (C+pay t w) ∧ Tab (dress t w)⁻¹ (C-pay t w) := by
  obtain ⟨C, h⟩ := gamma_est (1+ -1/4) (1+R) (by norm_num)
  refine ⟨C, fun t w lo hi => ?_⟩
  obtain ⟨u, v⟩ := h (1+w) (by simpa) (by simpa)
  rw [dress, mul_inv_rev, ← Complex.exp_neg]
  refine ⟨((tab_exp _).mul u).mono ?_, (v.mul (tab_exp _)).mono ?_⟩ <;>
    simp [pay] <;> linarith

lemma back_tab : ∃ C, ∀ (t : Setup) (w : ℂ), |w.re| ≤ 1/4 →
    Tab (back t w) (C - 2*w.re*(scale t.N+wind w.im)) := by
  obtain ⟨C, h⟩ := dress_tab (1/4)
  refine ⟨C+C, fun t w hw => ?_⟩
  obtain ⟨l, r⟩ := abs_le.mp hw
  refine ((tab_unit t.globe.root_norm.le).mul
    ((h t (-w) (by simp; linarith) (by simp; linarith)).1.mul
      (h t w (by linarith) r).2)).mono ?_
  simp [pay]; linarith

variable {R : ℝ} {z : ℂ}

private lemma pay_add (hw : |w.re| ≤ 1/4) (hz : 0 ≤ z.re) (hz' : z.re ≤ R) :
    pay t (w+z) - pay t w ≤
      z.re * (scale t.N + wind w.im) + (1+R+π/2) * |z.im| := by
  obtain ⟨l, r⟩ := abs_le.mp hw
  have a := abs_add_le (w.im+z.im) (-z.im)
  rw [add_neg_cancel_right, abs_neg] at a
  unfold pay
  rw [Complex.add_re, Complex.add_im]
  linarith [mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ π/2),
    mul_le_mul_of_nonneg_left ((wind_add w.im z.im).trans
      (add_le_add le_rfl (wind_le z.im)))
      (show 0 ≤ 1/2+(w.re+z.re) by linarith),
    mul_le_mul_of_nonneg_right (show 1/2+(w.re+z.re) ≤ 1+R by linarith) (abs_nonneg z.im)]

/-- Archimedean factor including 1/z. -/
def feather (w : ℂ) :=
  pole 0 (fun z => (dress t w)⁻¹ * dress t (w+z) * cexp (z^2))

lemma feather_diff (hw : |w.re| ≤ 1/4) (hz : 0 < z.re) :
    DifferentiableAt ℂ (feather t w) z := by
  have ne : z ≠ 0 := by rintro rfl; simp at hz
  exact (((differentiableAt_const _).mul
    ((dress_diff t (by simp; linarith [abs_le.mp hw])).comp _ (by fun_prop))).mul
    (by fun_prop)).div (by fun_prop) (pow_ne_zero _ ne)

variable {a : ℝ}

lemma feather_rapid (ha : 0 < a) (R : ℝ) :
    ∃ C, ∀ (t : Setup) (w z : ℂ), |w.re| ≤ 1/4 → a ≤ z.re → z.re ≤ R →
      Tab (feather t w z) (C + z.re * (scale t.N + wind w.im) - z.im^2/2) := by
  obtain ⟨C, h⟩ := dress_tab (1/4+R)
  refine ⟨(a^(1+0:ℕ))⁻¹ + C + C + R^2 + (1+R+π/2)^2/2, fun t w z hw l r => ?_⟩
  have hz := ha.le.trans l
  have b := ((h t w (by linarith [abs_le.mp hw]) (by linarith [abs_le.mp hw])).2.mul
    (h t (w+z) (by simp; linarith [abs_le.mp hw]) (by simp; linarith [abs_le.mp hw])).1).mul
    (tab_exp (z^2))
  refine (Tab.pole (f:=fun u => (dress t w)⁻¹ * dress t (w+u) * cexp (u^2))
    b ha (l.trans (le_abs_self _))).mono ?_
  rw [sq, Complex.mul_re]
  linarith [pay_add t hw hz r, pow_le_pow_left₀ hz r 2,
    sq_nonneg (|z.im|-(1+R+π/2)), sq_abs z.im]

lemma feather_tab (ha : 0 < a) (R : ℝ) :
    ∃ C, ∀ (t : Setup) (w z : ℂ), |w.re| ≤ 1/4 → a ≤ z.re → z.re ≤ R →
      Tab (feather t w z) (C + z.re * (scale t.N + wind w.im) - 2*wind z.im) := by
  obtain ⟨C, h⟩ := feather_rapid ha R
  refine ⟨C+2, fun t w z hw l r => (h t w z hw l r).mono ?_⟩
  linarith [wind_le z.im, sq_nonneg (|z.im|-2), sq_abs z.im]

/-! ## Series -/

lemma term_tab {η : ℝ} (he : 0 < η) :
    ∃ C, ∀ (t : Setup) (n : ℕ+) (u : ℂ),
      Tab (t.globe.term u n) (C + (-1/2-u.re+η)*ht n) := by
  obtain ⟨C, h⟩ := tau_exp he
  refine ⟨C, fun t n u => ?_⟩
  have b : Tab (t.L n) (C+η*ht n) := (t.divisor n).trans (h n)
  refine (b.mul (tab_exp _)).mono ?_
  simp; linarith

def petal (w : ℂ) (n : ℕ+) (z : ℂ) :=
  feather t w z * t.globe.term (w+z) n

def atom (w : ℂ) (n : ℕ+) :=
  scan 2 (petal t w n)

lemma petal_tab (ha : 0 < a) (R : ℝ) :
    ∃ C, ∀ (t : Setup) (w z : ℂ), |w.re| ≤ 1/4 → a ≤ z.re → z.re ≤ R → ∀ n,
      Tab (petal t w n z)
        (C + z.re * (scale t.N + wind w.im) + (-z.re)*ht n - 2*wind z.im) := by
  obtain ⟨C, h⟩ := feather_tab ha R
  obtain ⟨D, g⟩ := term_tab (by norm_num : (0:ℝ) < 1/4)
  refine ⟨C+D, fun t w z hw l r n => ((h t w z hw l r).mul (g t n (w+z))).mono ?_⟩
  rw [Complex.add_re]
  linarith [mul_le_mul_of_nonneg_right (abs_le.mp hw).1 (ht_nonneg n)]

lemma petal_float (hw : |w.re| ≤ 1/4) (n : ℕ+) (ha : 0 < a) (R : ℝ) :
    FloatOn a R (petal t w n) where
  diff z l _ := (feather_diff t hw (ha.trans_le l)).mul (by unfold Globe.term; fun_prop)
  tab := by
    obtain ⟨C, h⟩ := petal_tab ha R
    refine ⟨C + R*|scale t.N + wind w.im|, fun z l r => (h t w z hw l r n).mono ?_⟩
    have hz := ha.le.trans l
    linarith [mul_nonneg hz (ht_nonneg n),
      mul_le_mul_of_nonneg_left (le_abs_self (scale t.N + wind w.im)) hz,
      mul_le_mul_of_nonneg_right r (abs_nonneg (scale t.N + wind w.im))]

lemma atom_line (hw : |w.re| ≤ 1/4) (n : ℕ+) (ha : 0 < a) :
    Line a (petal t w n) (atom t w n) := by
  refine ⟨((petal_float t hw n ha a).line le_rfl le_rfl).1, ?_⟩
  rcases le_total a 2 with h|h
  · exact (petal_float t hw n ha 2).slide h
  · exact ((petal_float t hw n (by norm_num) a).slide h).symm

lemma half_series (hw : |w.re| ≤ 1/4) :
    HasSum (atom t w) (half t w) := by
  obtain ⟨C, h⟩ := petal_tab (show (0:ℝ)<2 by norm_num) 2
  refine ((pays_ht (-2) (by norm_num)).const_add
    (C + 2 * (scale t.N + wind w.im))).scan_sum
      (fun n => atom_line t hw n (by norm_num)) ?_ (fun n z hz => ?_)
  · intro z hz
    have hi : 1 < (w+z).re := by simp; linarith [abs_le.mp hw]
    have e : pole 0 (body t w) z = feather t w z * t.globe.std (w+z) := by
      rw [pole, body, feather, pole, t.globe.compL_eq (by linarith), t.globe_N, dress, dress]
      ring
    rw [e]
    exact (t.globe.std_sum hi).mul_left _
  · simpa only [hz] using h t w z hw hz.ge hz.le n

/-! ## Sharp truncation to H -/

def upto (H : ℝ) : Finset ℕ+ :=
  (Finset.Iic ⟨⌈rexp H⌉₊, by positivity⟩).filter fun n => ht n ≤ H

lemma mem_upto (H : ℝ) (n : ℕ+) : n ∈ upto H ↔ ht n ≤ H := by
  rw [upto, Finset.mem_filter, Finset.mem_Iic, and_iff_right_iff_imp]
  intro h
  exact Nat.cast_le.mp ((exp_ht n).ge.trans ((Real.exp_le_exp.mpr h).trans (Nat.le_ceil _)))

def cutoff (η T : ℝ) (w : ℂ) := (1+η)*T + 2*wind w.im

lemma atom_tab (ha : 0 < a) :
    ∃ C, ∀ (t : Setup) (w : ℂ), |w.re| ≤ 1/4 → ∀ n,
      Tab (atom t w n) (C + a * (scale t.N + wind w.im) - a*ht n) := by
  obtain ⟨C, h⟩ := petal_tab ha a
  refine ⟨C, fun t w hw n => (atom_line t hw n ha).tab _ fun z hz => ?_⟩
  simpa only [hz, neg_mul, sub_eq_add_neg] using h t w z hw hz.ge hz.le n

/-- Arbitrary power saving in the truncation. -/
lemma truncation (S D : ℝ) {η : ℝ} (he : 0 < η) :
    ∃ C, ∀ (t : Setup) (w : ℂ) (T : ℝ), |w.re| ≤ 1/4 → 0 ≤ T → scale t.N ≤ S+T →
      Tab (half t w - ∑ n ∈ upto (cutoff η T w), atom t w n) (C - D*T) := by
  obtain ⟨R, hR, hD⟩ : ∃ R : ℝ, 2 ≤ R ∧ D+2 ≤ R*η :=
    ⟨max 2 ((D+2)/η), le_max_left .., (div_le_iff₀ he).mp (le_max_right ..)⟩
  obtain ⟨C, h⟩ := atom_tab (show 0 < R+2 by linarith)
  have p := pays_ht (-2) (by norm_num)
  refine ⟨fee (fun n => -2*ht n) + C + (R+2)*S, fun t w T hw ht' b => ?_⟩
  let I := upto (cutoff η T w)
  have hs := half_series t hw
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_compl (s:=I), add_sub_cancel_left]
  let U := (I : Set ℕ+)ᶜ
  refine ((p.sub U).total (C+(R+2)*S-D*T) (fun n => (h t w hw n).mono ?_)).mono ?_
  · have nh := lt_of_not_ge ((mem_upto _ _).not.mp n.property)
    unfold cutoff at nh
    linarith [mul_le_mul_of_nonneg_left b (show 0 ≤ R+2 by linarith),
      mul_le_mul_of_nonneg_right hD ht', mul_le_mul_of_nonneg_right hR (wind_nonneg w.im),
      mul_le_mul_of_nonneg_left nh.le (show 0 ≤ R by linarith)]
  · rw [← add_sub_assoc, ← add_assoc]
    gcongr
    exact p.fee_inj _ Subtype.val_injective (fun _ => le_rfl)

end Large
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment
