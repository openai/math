module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator.Shear
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Polynomial.Basic

/-!
# Differentiating Γ-power kernels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator

open Polynomial Real MeasureTheory Set Filter

variable (n : ℕ)

/-- Polynomial corresponding to applying `∂ + c`. -/
def act (c : ℝ) (P : ℝ[X]) : ℝ[X] :=
  C (-((n:ℝ)+1)⁻¹) * (P - derivative P) * X + C (c+1/2) * P

def amp (P : ℝ[X]) (t : ℝ) (u : V n) : ℝ :=
  exp (t/2-z n t u) * P.eval (z n t u)

def ker (P : ℝ[X]) (t : ℝ) : ℝ := ∫ u, amp n P t u

private lemma slow (P : ℝ[X]) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 ≤ x → |P.eval x| ≤ M * exp (x/2) := by
  let f k := |P.coeff k| * 2^k * k.factorial
  refine ⟨∑ k ∈ Finset.range (P.natDegree+1), f k, by unfold f; positivity, fun x hx => ?_⟩
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_of_nonneg (pow_nonneg hx k)]
  have h := pow_div_factorial_le_exp (x/2) (by positivity) k
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by unfold f; positivity))
  apply le_of_eq
  rw [div_pow]
  unfold f
  field_simp

private lemma dom (P : ℝ[X]) (r : ℝ) :
    ∃ g : V n → ℝ, Integrable g ∧ ∀ t ∈ Icc (r-1) (r+1), ∀ u, ‖amp n P t u‖ ≤ g u := by
  obtain ⟨M,hM,h⟩ := slow P
  let a := r-1-(n+1)
  refine ⟨_, (integrable_exp_z n a).const_mul (M * exp ((r+1)/2)), ?_⟩
  rintro t ⟨ht,ht'⟩ u
  have h2 := z_mono n ht u
  rw [show r-1 = a+(n+1) by unfold a; ring, z_add, div_self (by positivity)] at h2
  have h2' := mul_le_mul_of_nonneg_right (add_one_le_exp 1) (z_pos n a u).le
  rw [amp, norm_mul, Real.norm_of_nonneg (exp_pos _).le]
  refine le_trans (mul_le_mul_of_nonneg_left (h _ (z_pos ..).le) (exp_pos _).le) ?_
  rw [mul_left_comm, mul_assoc _ _ (exp (-_)), ← exp_add, ← exp_add]
  gcongr 2
  linarith

variable (P : ℝ[X])

lemma integrable_amp (t : ℝ) : Integrable (amp n P t) := by
  obtain ⟨g,hg,h⟩ := dom n P t
  have hz : Continuous (z n t) := by unfold z; fun_prop
  exact hg.mono' (Continuous.aestronglyMeasurable (by
    unfold amp
    exact (by fun_prop : Continuous _).mul (P.differentiable.continuous.comp hz)))
    (.of_forall (h _ ⟨by linarith, by linarith⟩))

lemma amp_deriv (t u) : HasDerivAt (fun s => amp n P s u) (amp n (act n 0 P) t u) t := by
  have hz : HasDerivAt (fun s => z n s u) (z n t u * (n+1:ℝ)⁻¹) t := by
    unfold z
    have h := ((hasDerivAt_id' t).div_const (n+1)).exp
    convert! (h.mul_const _).add (h.mul_const _) using 1
    ring
  convert! (((hasDerivAt_id' t).div_const 2).sub hz).exp.mul ((P.hasDerivAt _).comp t hz) using 1
  simp [amp, act]
  ring

lemma ker_deriv (t) : HasDerivAt (ker n P) (ker n (act n 0 P) t) t := by
  obtain ⟨g,hg,h⟩ := dom n (act n 0 P) t
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := amp n P) (F' := amp n (act n 0 P))
    (Icc_mem_nhds (by linarith) (by linarith))
    (.of_forall fun _ => (integrable_amp ..).1) (integrable_amp ..) (integrable_amp ..).1
    (.of_forall fun _ s hs => h s hs _) hg (.of_forall fun _ _ _ => amp_deriv ..)).2

lemma ker_act (c t) :
    ker n (act n c P) t = ker n (act n 0 P) t + c * ker n P t := by
  unfold ker
  rw [← integral_const_mul, ← integral_add (integrable_amp ..) ((integrable_amp ..).const_mul _)]
  congr 1
  ext1 u
  simp [amp, act]
  ring

lemma ker_neg (t) : ker n (-P) t = -ker n P t := by simp [ker, amp, integral_neg]

lemma act_top (c) :
    (act n c P).degree = P.degree + 1 ∧
    (act n c P).leadingCoeff = -((n:ℝ)+1)⁻¹ * P.leadingCoeff := by
  by_cases h : P = 0
  · simp [act, h]
  have hd := degree_derivative_lt h
  have he : (C (-((n:ℝ)+1)⁻¹) * (P - derivative P) * X).degree = P.degree + 1 := by
    rw [degree_mul, degree_C_mul_of_isUnit _, degree_X, degree_sub_eq_left_of_degree_lt hd]
    rw [isUnit_iff_ne_zero, neg_ne_zero]; positivity
  have he' : (C (c+1/2) * P).degree < _ := (show _ < P.degree + 1 from ?_).trans_eq he.symm
  · unfold act
    rw [degree_add_eq_left_of_degree_lt he', he, add_comm (_ * X),
      leadingCoeff_add_of_degree_lt he', leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_X, leadingCoeff_sub_of_degree_lt hd, mul_one]
    exact ⟨rfl,rfl⟩
  · rw [degree_mul, degree_eq_natDegree h, add_comm _ 1]
    exact lt_of_le_of_lt (add_le_add_left degree_C_le _) (by norm_cast; omega)

def echo : ℝ[X] :=
  -act n 1 (act n (-1) (act n (1/2) (act n (-(1/2)) 1)))

lemma echo_degree : (echo n).degree = 4 := by
  simp only [echo, degree_neg, (act_top ..).1, degree_one]
  norm_num

lemma echo_lead : (echo n).leadingCoeff = -((n:ℝ)+1)⁻¹ ^ 4 := by
  simp only [echo, leadingCoeff_neg, (act_top ..).2, leadingCoeff_one]
  ring

private lemma ker_lt {t : ℝ}
    (h : ∀ x, exp (t/(n+1)) * (n+1) ≤ x → P.eval x < 0) : ker n P t < 0 := by
  have h' u : 0 < -amp n P t u :=
    neg_pos_of_neg (mul_neg_of_pos_of_neg (exp_pos _) (h _ (z_lb ..)))
  rw [ker, ← neg_pos, ← integral_neg, integral_pos_iff_support_of_nonneg
    (fun u => (h' u).le) (integrable_amp n P t).neg]
  simp [Function.support, (h' _).ne']
  exact NeZero.ne _

lemma ker_echo_tail : ∀ᶠ t in atTop, ker n (echo n) t < 0 := by
  obtain ⟨x,hx⟩ := eventually_atTop.mp (((echo n).tendsto_atBot_of_leadingCoeff_nonpos
    (by rw [echo_degree]; norm_num) (by rw [echo_lead, neg_nonpos]; positivity)).eventually
    (eventually_lt_atBot 0))
  have d : 0 < (n:ℝ)+1 := by positivity
  filter_upwards [((tendsto_exp_atTop.comp (tendsto_id.atTop_div_const d)).atTop_mul_const d).eventually
    (eventually_ge_atTop x)] with t ht
  exact ker_lt _ _ fun _ hy => hx _ (ht.trans hy)

lemma echo_eval (x) : (echo 0).eval x =
    let y := x - 6;
    -y^4 - 16*y^3 - 341/4*y^2 - 313/2*y - 30 := by
  simp only [echo, act, derivative_add, derivative_mul, derivative_sub,
    derivative_C, derivative_X, derivative_one, derivative_zero]
  simp
  ring

lemma ker_echo_sharp {t} (h : 6 ≤ exp t) : ker 0 (echo 0) t < 0 := by
  apply ker_lt
  intro x hx
  rw [echo_eval]
  have : 0 ≤ x-6 := sub_nonneg.mpr (h.trans (by simpa using hx))
  apply neg_pos.mp
  dsimp
  generalize x-6 = y at *
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
  positivity

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator
