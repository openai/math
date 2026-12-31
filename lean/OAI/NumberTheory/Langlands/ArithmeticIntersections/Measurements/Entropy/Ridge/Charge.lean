module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Bound

/-!
# Nonnegativity of the charge
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge

open Real (log)

theorem slope_pos {M : ℝ} (h : 1 ≤ M) (J i : ℕ) : 0 < slope M J i :=
  mul_pos (by linarith) (alpha_pos _ _)

theorem one_le_slope {M : ℝ} (h : 1 ≤ M) (J i : ℕ) : 1 ≤ slope M J i :=
  one_le_mul_of_one_le_of_one_le h (one_le_alpha _ _)

theorem slope_strictMono {M : ℝ} (h : 1 ≤ M) {J : ℕ} (hJ : 0 < J) :
    StrictMono (slope M J) :=
  fun _ _ hk => mul_lt_mul_of_pos_left (alpha_strictMono hJ hk) (by linarith)

/-- Square-root rationals needed for angular weights. -/
theorem aperture_pos {l h : ℝ} (hl : 0 < l) (hh : l < h) : 0 < aperture l h := by
  unfold aperture
  have hp := hl.trans hh
  refine half_pos (sub_pos.mpr ?_)
  rw [div_lt_div_iff₀ (by positivity) (by positivity),
    ← sq_lt_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linear_combination (l+h)*hh


theorem aperture_add (l m h : ℝ) :
    aperture l m + aperture m h = aperture l h := by unfold aperture; ring

theorem mul_aperture_le {l h : ℝ} (hl : 0 < l) (hh : l < h) :
    l * aperture l h ≤ (1/l - 1/h)/2 := by
  have hp := hl.trans hh
  let u := Real.sqrt (1+l^2)
  let v := Real.sqrt (1+h^2)
  have uu : u^2 = 1+l^2 := Real.sq_sqrt (by positivity)
  have vv : v^2 = 1+h^2 := Real.sq_sqrt (by positivity)
  have lu : l ≤ u := le_of_sq_le_sq (by linarith) (by unfold u; positivity)
  have hv : h ≤ v := le_of_sq_le_sq (by linarith) (by unfold v; positivity)
  have up := hl.trans_le lu
  have vp := hp.trans_le hv
  have eq : (h*u-l*v)*(h*u+l*v) = (h-l)*(h+l) := by
    linear_combination h^2*uu - l^2*vv
  have small : (h+l) * l ≤ h*u + l*v := by rw [add_mul]; gcongr; exact hh.le.trans hv
  have : h*u-l*v ≤ (h-l)/l := by
    rw [le_div_iff₀ hl]
    apply le_of_mul_le_mul_right _ (show 0 < h*u+l*v by positivity)
    linear_combination l*eq + (h-l)*small
  change l * ((h / v - l / u)/2) ≤ _
  rw [div_sub_div _ _ vp.ne' up.ne', div_sub_div _ _ hl.ne' hp.ne',
    one_mul, mul_one, ← mul_div_assoc, ← mul_div_assoc]

  rw [mul_comm v l, mul_comm l h]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine div_le_div₀ (sub_nonneg.mpr hh.le) ?_ (by positivity) (by gcongr)
  rw [mul_comm]
  exact (le_div_iff₀ hl).mp this

theorem K_nonneg {d ℓ : ℝ} (hd : 1 ≤ d) (ht : ℓ ≤ log 2) {q N : ℕ}
    (hN : 0 < N) (hdvd : 2^q ∣ N) :
    0 ≤ d * log N - q * ℓ := by
  have h : (2:ℝ)^q ≤ N := by exact_mod_cast Nat.le_of_dvd hN hdvd
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  rw [sub_nonneg]
  calc
    _ ≤ q * log 2 := by gcongr
    _ ≤ log N := by rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h
    _ ≤ _ := le_mul_of_one_le_left (Real.log_nonneg hn) hd

theorem charge_nonneg
    {d C R CI a b ℓ M : ℝ}
    (hd : 1 ≤ d) (hR : 1 ≤ R) (hCI : 1 ≤ CI)
    (ha : 0 < a) (hb : a < b) (he : ℓ = log (b/a)) (ht : ℓ < log 2)
    (hM : 1 ≤ M)
    {J q N : ℕ} (hJ : 0 < J) (hq : 0 < q) (hN : 0 < N) (hdvd : 2^q ∣ N)
    (S : Model d C)
    {Y : ℕ → ℕ → Report} (hy : Choice S.pack a b M J q N Y)

    {j : ℕ} (hj : j < J) :
    0 ≤ charge d R CI ℓ M J q N Y j := by
  have ha' := alpha_pos J j
  have hz := slope_pos hM J (J^2)
  have M0 : 0 < M := by linarith
  have d0 : 0 < d := by linarith
  have R0 : 0 < R := by linarith
  have CI0 : 0 < CI := by linarith
  dsimp only [charge]
  refine add_nonneg (Finset.sum_nonneg ?_) (mul_nonneg (by positivity)
    (add_nonneg (div_nonneg (mul_nonneg d0.le (Real.log_nonneg
      (by simp))) (by positivity))
      (div_nonneg (K_nonneg hd ht.le hN hdvd) (by positivity))))
  intro i hi
  have yi := hy j hj i hi
  have zu := slope_pos hM J i
  have h₁ := slope_strictMono hM hJ (Nat.lt_succ_self i)
  have zv := zu.trans h₁
  let A := alpha J j * a / slope M J i
  have Ap : 0 < A := by unfold A; positivity
  have hx : alpha J j * a / slope M J (i+1) ≤ A :=
    div_le_div_of_nonneg_left (by positivity) zu h₁.le
  have hxy : A < alpha J j * b / slope M J i :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hb ha') zu
  have yi' := S.weaken ⟨one_le_slope hM _ _, h₁, hq, by positivity, hx.trans_lt hxy, hN⟩ yi
    hq le_rfl hx hxy le_rfl
  have valid : Valid _ _ _ _ _ _ :=
    Valid.mk (one_le_slope hM _ _) h₁ hq Ap hxy hN

  have e : log ((alpha J j * b / slope M J i) / A) = ℓ := by
    rw [he]
    unfold A
    congr 1
    field_simp
  have he' := S.exact_ent valid yi' (.inl rfl)
    (by rw [e]; norm_num; exact ht.le) hdvd
  rw [e] at he'
  refine mul_nonneg (add_nonneg ?_
    (mul_nonneg (by positivity) (sub_nonneg.mpr he'))) (aperture_pos zu h₁).le
  exact le_trans (div_nonneg (mul_nonneg
    (mul_nonneg (by positivity) (sub_nonneg.mpr (one_div_le_one_div_of_le Ap hxy.le)))
    (S.ent_nonneg valid yi')) d0.le)
    (S.harvest valid yi')

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge
