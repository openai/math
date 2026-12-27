module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Spoke


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Set Filter MeasureTheory Complex
open scoped Real Topology

def lensSingle (j : ℤ) (s : ℂ) : ℂ := Gammaℝ (s + j.natAbs)

def lensSign (j : ℤ) : ℂ := if j < 0 then (-1)^j.natAbs else 1

def lensG (n : ℕ) (s : ℂ) : ℂ :=
  lensSingle (n+1) s * lensSingle (n-1) s

def lensP : ℕ → ℂ → ℂ
| 0, _ => 1
| 1, _ => 1
| t+2, s => (s - (t+1)) / (2*π) * lensP (t+1) (s+1)

theorem lensSingle_neg (j : ℤ) (s : ℂ) : lensSingle (-j) s = lensSingle j s := by
  simp [lensSingle]

theorem lensSingle_ne_zero (j : ℤ) {s : ℂ} (hs : 0 < s.re) : lensSingle j s ≠ 0 := by
  apply Gammaℝ_ne_zero_of_re_pos; simp; positivity

theorem differentiableAt_lensSingle (j : ℤ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (lensSingle j) s := by
  have h : DifferentiableAt ℂ (fun s => (lensSingle j s)⁻¹) s :=
    (differentiable_Gammaℝ_inv _).comp s (differentiableAt_id.add_const _)
  change DifferentiableAt ℂ (lensSingle j)⁻¹ s at h
  simpa using h.inv (inv_ne_zero (lensSingle_ne_zero j hs))

theorem lensG_ne_zero (n : ℕ) {s : ℂ} (hs : 0 < s.re) : lensG n s ≠ 0 :=
  mul_ne_zero (lensSingle_ne_zero _ hs) (lensSingle_ne_zero _ hs)

theorem differentiableAt_lensG (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (lensG n) s :=
  (differentiableAt_lensSingle _ hs).mul (differentiableAt_lensSingle _ hs)

theorem differentiable_lensP (n : ℕ) : Differentiable ℂ (lensP n) := by
  induction n with
  | zero => rw [show lensP 0 = fun _ => 1 from funext fun _ => by rw [lensP]]; fun_prop
  | succ n ih =>
    cases n with
    | zero => rw [show lensP 1 = fun _ => 1 from funext fun _ => by rw [lensP]]; fun_prop
    | succ t =>
      change Differentiable ℂ (fun s => lensP (t+2) s)
      simp only [lensP]
      exact .mul (by fun_prop) (ih.comp (by fun_prop))

namespace Lens

theorem lensG_zero (s : ℂ) :
    lensG 0 s = Gammaℝ (s+1) * Gammaℝ (s+1) := by
  simp [lensG, lensSingle]

theorem lensG_succ (t : ℕ) (s : ℂ) :
    lensG (t+1) s = Gammaℝ (s+t+2) * Gammaℝ (s+t) := by
  unfold lensG lensSingle
  rw [show (↑(t+1) : ℤ) + 1 = ((t+2 : ℕ) : ℤ) from by push_cast; ring,
      show (↑(t+1) : ℤ) - 1 = t from by push_cast; ring,
      Int.natAbs_natCast, Int.natAbs_natCast]
  push_cast; rw [add_assoc]

theorem gamma_even (t : ℕ) :
    Gammaℝ (2*((t:ℂ)+1)) = t.factorial / (π:ℂ)^(t+1) := by
  rw [Gammaℝ_def, neg_div, mul_div_cancel_left₀ _ two_ne_zero,
    Gamma_nat_eq_factorial, cpow_neg, ← Nat.cast_add_one, cpow_natCast]
  ring

end Lens

open Lens

theorem lensG_center : lensG 0 1 = 1 / (π:ℂ)^2 := by
  rw [lensG_zero, show (1:ℂ)+1 = 2*((0:ℕ)+1) from by norm_num, gamma_even]
  simp; ring

theorem lensG_high (t : ℕ) :
    lensG (t+1) (t+2) = (t+1).factorial * (t.factorial : ℂ) / (π:ℂ)^(2*t+3) := by
  rw [lensG_succ]
  rw [show (t:ℂ)+2+t+2 = 2*((t+1:ℕ)+1) from by push_cast; ring,
      show (t:ℂ)+2+t = 2*((t:ℂ)+1) from by ring, gamma_even, gamma_even,
      div_mul_div_comm, ← pow_add, show t+1+1+(t+1) = 2*t+3 from by ring]

theorem lensP_high (t : ℕ) :
    lensP (t+1) (-t) = (-1)^t * t.factorial / (π:ℂ)^t := by
  induction t with
  | zero => simp [lensP]
  | succ t ih =>
    rw [lensP, Nat.cast_succ, show -((t:ℂ)+1)+1 = -(t:ℂ) from by ring, ih,
      Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    ring

namespace Lens

def polar (n : ℕ) (s : ℂ) : ℂ :=
  ∫ x in (0:ℝ)..π, gobo n s x

theorem angular_deriv (n : ℕ) {s : ℂ} (hs : s ≠ 0) (x : ℝ) (hx : x ∈ Ioo 0 π) :
    HasDerivAt (fun x => (Real.sin x : ℂ)^s * (-I * (-I * exp (x*I))^n))
      (s * gobo (n+1) s x - (s-n) * gobo n (s+1) x) x := by
  have hn := (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  have h := (hasDerivAt_ofReal_cpow_const hn hs).scomp x (Real.hasDerivAt_sin x)
  have h' : HasDerivAt (fun x : ℝ => -I * (-I * exp (x*I))^n)
      (n * (-I * exp (x*I))^n) x := by
    simp only [mul_pow, ← exp_nat_mul]
    convert! (hasDerivAt_id' x).ofReal_comp.mul_const I |>.const_mul (n : ℂ) |>.cexp
      |>.const_mul ((-I)^n) |>.const_mul (-I) using 1
    rw [ofReal_one]
    linear_combination (n:ℂ) * (-I)^n * exp (n * (x*I)) * I_sq
  have e : (Real.sin x : ℂ)^s = (Real.sin x : ℂ)^(s-1) * Real.sin x := by
    simpa using cpow_add (s-1) 1 (ofReal_ne_zero.mpr hn)
  convert! h.mul h' using 1
  unfold gobo
  simp only [Function.comp_apply, pow_succ, add_sub_cancel_right, e, real_smul]
  have p : -I * exp (x*I) = Real.sin x - I * Real.cos x := by
    rw [exp_mul_I, ← ofReal_sin, ← ofReal_cos]
    linear_combination - (Real.sin x : ℂ) * I_sq
  rw [p]; ring

open intervalIntegral

theorem angular_step (n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    s * polar (n+1) s = (s-n) * polar n (s+1) := by
  have sp : 0 < s.re := zero_lt_one.trans hs
  have sn : s ≠ 0 := by rintro rfl; simp at sp
  have h := ((continuous_gobo (n+1) hs).intervalIntegrable (μ := volume) 0 π).const_mul s
  have h' := ((continuous_gobo n (by simp [sp] : 1 < (s+1).re)).intervalIntegrable (μ := volume) 0 π).const_mul (s-n)
  have e := integral_eq_sub_of_hasDerivAt_of_le Real.pi_pos.le
    (((continuous_ofReal_cpow_const sp).comp Real.continuous_sin).continuousOn.mul (by fun_prop))
    (angular_deriv n sn) (h.sub h')
  rw [intervalIntegral.integral_sub h h', intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at e
  simpa [polar, zero_cpow sn, sub_eq_zero] using e

theorem angular_half {s : ℂ} (hs : 1 < s.re) :
    polar 0 s = ∫ x in (0:ℝ)..π/2, 2 * gobo 0 s x := by
  have h := continuous_gobo 0 hs
  have e := integral_comp_sub_left (a := 0) (b := π/2) (gobo 0 s) π
  rw [show π - π/2 = π/2 from by ring, sub_zero] at e
  rw [polar, ← integral_add_adjacent_intervals
    (h.intervalIntegrable 0 (π/2)) (h.intervalIntegrable _ _), ← e]
  rw [intervalIntegral.integral_const_mul, two_mul]; simp [gobo]

private theorem pow_sq_mul {x : ℝ} (hx : 0 < x) (s : ℂ) :
    x * ((x^2:ℝ) : ℂ)^(s/2-1) = (x:ℂ)^(s-1) := by
  have h := cpow_mul_ofReal_nonneg hx.le 2 (s/2-1)
  rw [Real.rpow_two, ofReal_ofNat] at h
  rw [← h]
  conv_lhs => lhs; rw [← cpow_one (x:ℂ)]
  rw [← cpow_add _ _ (ofReal_ne_zero.mpr hx.ne')]
  congr 1; ring

theorem angular_zero {s : ℂ} (hs : 1 < s.re) :
    polar 0 s = betaIntegral (s/2) (1/2) := by
  rw [angular_half hs]
  let f (x : ℝ) := Real.sin x ^ 2
  let d (x : ℝ) := 2 * Real.sin x * Real.cos x
  let g (y : ℝ) := (y:ℂ)^(s/2-1) * (1-(y:ℂ))^((1:ℂ)/2-1)
  have hp := Real.pi_pos
  have hpos (x) (hx : x ∈ uIoo 0 (π/2)) :
      0 < Real.sin x ∧ 0 < Real.cos x := by
    rw [uIoo_of_le (by positivity : 0 ≤ π/2)] at hx
    rcases hx with ⟨xl, xr⟩
    exact ⟨Real.sin_pos_of_pos_of_lt_pi xl (by linarith),
      Real.cos_pos_of_mem_Ioo ⟨by linarith, xr⟩⟩
  have he : (∫ x in (0:ℝ)..π/2, d x • (g ∘ f) x) = ∫ y in f 0..f (π/2), g y := by
    refine integral_deriv_smul_comp_of_deriv_nonneg (by unfold f; fun_prop) ?_ ?_
    · intro x _; simpa [d] using! (Real.hasDerivAt_sin x).pow 2
    · intro x hx; obtain ⟨h, h'⟩ := hpos x hx; unfold d; positivity
  rw [show f 0 = 0 from by simp [f], show f (π/2) = 1 from by simp [f]] at he
  refine Eq.trans (integral_congr_uIoo ?_) he
  intro x hx
  dsimp only [f, d, g, gobo, Function.comp_apply]
  have ee : 1 - ((Real.sin x ^ 2 : ℝ) : ℂ) = ((Real.cos x ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast (by linarith [Real.sin_sq_add_cos_sq x] :
      1 - Real.sin x ^ 2 = Real.cos x ^ 2)
  obtain ⟨hp₁, hp₂⟩ := hpos x hx
  have h₂ := pow_sq_mul hp₂ 1
  rw [sub_self, cpow_zero] at h₂
  rw [ee, real_smul, ofReal_mul, ofReal_mul, ofReal_ofNat, pow_zero, ← pow_sq_mul hp₁ s]
  conv_lhs => rhs; rhs; rw [← h₂]
  ring

theorem beta_deligne {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    Gammaℝ (s+t) * betaIntegral (s/2) (t/2) = Gammaℝ s * Gammaℝ t := by
  unfold Gammaℝ
  rw [mul_assoc, add_div, ← Gamma_mul_Gamma_eq_betaIntegral
    (by simp; positivity) (by simp; positivity)]
  rw [neg_add, add_div, cpow_add _ _ (ofReal_ne_zero.mpr Real.pi_ne_zero)]
  ring

theorem polar_beta (n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    lensG n s * polar n s = lensP n s * Gammaℂ s := by
  induction n generalizing s with
  | zero =>
    rw [lensG_zero, angular_zero hs, mul_assoc, beta_deligne (by linarith) (by simp),
      Gammaℝ_one, lensP, ← Gammaℝ_mul_Gammaℝ_add_one]
    ring
  | succ n ih =>
    have sn : s ≠ 0 := by rintro rfl; norm_num at hs
    have sp : 1 < (s+1).re := by simp; linarith
    have e := angular_step n hs
    cases n with
    | zero =>
      rw [Nat.cast_zero, sub_zero] at e
      rw [mul_left_cancel₀ sn e, angular_zero sp, lensG_succ, lensP, Nat.cast_zero,
        add_zero, show s+2 = s+1+1 from by ring, mul_comm (Gammaℝ _), mul_assoc,
        beta_deligne (zero_lt_one.trans sp) (by simp), Gammaℝ_one, ← Gammaℝ_mul_Gammaℝ_add_one]
      ring
    | succ t =>
      have eg : lensG (t+2) s = lensG (t+1) (s+1) := by
        rw [lensG_succ, lensG_succ, Nat.cast_succ]; ring_nf
      apply mul_left_cancel₀ sn
      rw [mul_left_comm, e, eg, mul_left_comm, ih sp, Gammaℂ_add_one sn, lensP,
        Nat.cast_succ]
      ring

end Lens

theorem lensSign_natCast (m : ℕ) : lensSign m = 1 := by
  simp [lensSign]

theorem lensSign_neg_natCast (m : ℕ) : lensSign (-(m:ℤ)) = (-1)^m := by
  cases m with
  | zero => simp [lensSign]
  | succ t =>
    rw [lensSign, _root_.ite_eq_left (by omega), Int.natAbs_neg, Int.natAbs_natCast]

theorem lensSign_pair (t : ℕ) :
    lensSign (port (t+1)) * lensSign (stern (t+1)) = (-1)^t := by
  rw [show port (t+1) = ↑(t+2) by simp [port]; omega,
      show stern (t+1) = -↑t by simp [stern], lensSign_natCast, lensSign_neg_natCast, one_mul]

lemma lensG_pair (n : ℕ) (s : ℂ) :
    lensSingle (port n) s * lensSingle (stern n) s = lensG n s := by
  cases n with
  | zero => simp [lensG,lensSingle,port,stern]
  | succ t =>
    rw [show stern (t+1) = -((t+1 : ℕ) - (1 : ℤ)) by simp [stern], lensSingle_neg]
    simp [port,lensG]

theorem gobo_beta (n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    lensG n s * (∫ θ in Set.Ioo 0 π, gobo n s θ) =
      lensP n s * (2 * (2 * π) ^ (-s) * Gamma s) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  exact polar_beta n hs

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
