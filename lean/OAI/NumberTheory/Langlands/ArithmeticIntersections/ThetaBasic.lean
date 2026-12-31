module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaDefs

/-!
# Theta estimates

We work with the family `T k` of Gaussian moments. Derivatives are simple linear
combinations and the basic bound has exponential growth on the left and doubly
exponential decay on the right. For `thetaB` itself we get both tails by symmetry.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Real
open Set Filter
open scoped ContDiff

namespace ThetaAux

def u (n : ℕ) (x : ℝ) : ℝ := π * ((n : ℝ)+1)^2 * exp (2*x)

def term (k n : ℕ) (x : ℝ) : ℝ :=
  exp (x/2) * u n x ^ k * exp (-u n x)

def T (k : ℕ) (x : ℝ) : ℝ := ∑' n, term k n x

lemma u_pos (n : ℕ) (x : ℝ) : 0 < u n x := by unfold u; positivity

lemma term_pos (k n : ℕ) (x : ℝ) : 0 < term k n x := by
  have := u_pos n x
  unfold term
  positivity

def envelope (x : ℝ) : ℝ := exp (-(3/2)*x - exp (2*x))

lemma envelope_pos (x : ℝ) : 0 < envelope x := exp_pos _

lemma antitone_envelope : Antitone envelope := by
  intro x y h
  apply exp_le_exp_of_le
  refine sub_le_sub (by linarith) ?_
  gcongr

lemma term_bound (k : ℕ) :
    ∃ v : ℕ → ℝ, (∀ n, 0 ≤ v n) ∧ Summable v ∧
      ∀ n x, term k n x ≤ v n * envelope x := by
  let C := (k+1).factorial * (2:ℝ)^(k+1)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨fun n => C/π * (1 / ((n : ℝ)+1)^2), fun _ => by positivity, ?_, ?_⟩
  · apply Summable.mul_left
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  intro n x
  have hu := u_pos n x
  have hu' : 2 * exp (2*x) ≤ u n x := by
    unfold u
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact two_le_pi.trans
      (le_mul_of_one_le_right pi_pos.le (one_le_pow₀ (by simp)))
  have b : u n x ^ (k+1) ≤ C * exp (u n x / 2) := by
    have h := pow_div_factorial_le_exp (u n x / 2) (by positivity) (k+1)
    rw [div_pow, div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)] at h
    exact h.trans_eq (by unfold C; ring)
  apply le_of_mul_le_mul_left _ hu
  calc
    u n x * term k n x = u n x ^ (k+1) * exp (x/2 - u n x) := by
      simp only [term, sub_eq_add_neg, exp_add, pow_succ]
      ring
    _ ≤ (C * exp (u n x / 2)) * exp (x/2 - u n x) :=
      mul_le_mul_of_nonneg_right b (exp_pos _).le
    _ ≤ C * (exp (2*x) * envelope x) := by
      rw [mul_assoc, envelope, ← exp_add, ← exp_add]
      apply mul_le_mul_of_nonneg_left (exp_le_exp_of_le (by linarith)) hC
    _ = _ := by
      unfold u
      field_simp

lemma term_summable (k : ℕ) (x : ℝ) : Summable fun n => term k n x := by
  obtain ⟨v, _, hv, b⟩ := term_bound k
  exact (hv.mul_right (envelope x)).of_nonneg_of_le (fun n => (term_pos k n x).le) fun n => b n x

lemma hasDerivAt_u (n : ℕ) (x : ℝ) : HasDerivAt (u n) (2 * u n x) x := by
  apply (((hasDerivAt_id' x).const_mul 2).exp.const_mul (π * ((n:ℝ)+1)^2)).congr_deriv
  unfold u
  ring

lemma hasDerivAt_term (k n : ℕ) (x : ℝ) : HasDerivAt (term k n)
    ((2*(k:ℝ)+1/2) * term k n x - 2 * term (k+1) n x) x := by
  have hu := hasDerivAt_u n x
  apply (((((hasDerivAt_id' x).div_const 2).exp).fun_mul (hu.fun_pow k)).fun_mul
    hu.fun_neg.exp).congr_deriv
  cases k <;> simp only [term, Nat.add_sub_cancel] <;> ring

lemma hasDerivAt_T (k : ℕ) (x : ℝ) :
    HasDerivAt (T k) ((2*(k:ℝ)+1/2) * T k x - 2 * T (k+1) x) x := by
  obtain ⟨v, hv, sv, bv⟩ := term_bound k
  obtain ⟨w, hw, sw, bw⟩ := term_bound (k+1)
  let C := 2*(k:ℝ)+1/2
  have hx : x ∈ Ioi (x-1) := by simp
  unfold T
  rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_sub
    ((term_summable k x).mul_left _) ((term_summable (k+1) x).mul_left _)]
  refine hasDerivAt_tsum_of_isPreconnected
    (((sv.mul_left C).add (sw.mul_left 2)).mul_right (envelope (x-1)))
    isOpen_Ioi isPreconnected_Ioi (fun n y _ => hasDerivAt_term k n y) ?_
    hx (term_summable k x) hx
  intro n y hy
  change _ ≤ (C * v n + 2 * w n) * envelope (x-1)
  have hC : 0 ≤ C := by unfold C; positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (antitone_envelope (le_of_lt hy))
    (add_nonneg (mul_nonneg hC (hv n)) (mul_nonneg (by norm_num) (hw n))))
  rw [add_mul _ _ (envelope y), mul_assoc, mul_assoc]
  refine (norm_sub_le _ _).trans ?_
  rw [Real.norm_of_nonneg (mul_nonneg hC (term_pos _ _ _).le),
    Real.norm_of_nonneg (mul_nonneg (by norm_num) (term_pos _ _ _).le)]
  exact add_le_add (mul_le_mul_of_nonneg_left (bv n y) hC)
    (mul_le_mul_of_nonneg_left (bw n y) (by norm_num))

lemma deriv_T (k : ℕ) :
    deriv (T k) = fun x => (2*(k:ℝ)+1/2) * T k x - 2 * T (k+1) x :=
  funext fun x => (hasDerivAt_T k x).deriv

lemma contDiff_T (k : ℕ) : ContDiff ℝ ∞ (T k) := by
  have d j : Differentiable ℝ (T j) := fun x => (hasDerivAt_T j x).differentiableAt
  apply contDiff_infty.mpr
  intro n
  induction n generalizing k with
  | zero => simpa using (d k).continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, deriv_T]
    exact ⟨d k, by simp, (contDiff_const.mul (ih k)).sub (contDiff_const.mul (ih _))⟩

def Bounded (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C * envelope x

lemma bounded_combo (m n i : ℕ) (a b : ℝ)
    (h : Bounded (iteratedDeriv i (T m))) (h' : Bounded (iteratedDeriv i (T n))) :
    Bounded (iteratedDeriv i (fun x => a * T m x - b * T n x)) := by
  obtain ⟨C, hC, hc⟩ := h
  obtain ⟨D, hD, hd⟩ := h'
  refine ⟨|a| * C + |b| * D, by positivity, fun x => ?_⟩
  have d k : ContDiffAt ℝ i (T k) x :=
    (contDiff_infty.mp (contDiff_T k) i).contDiffAt
  rw [show (fun x => a * T m x - b * T n x) =
      (fun x => a * T m x) - (fun x => b * T n x) from rfl,
    iteratedDeriv_sub (contDiffAt_const.mul (d m)) (contDiffAt_const.mul (d n)),
    iteratedDeriv_const_mul _ (d m), iteratedDeriv_const_mul _ (d n)]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, add_mul _ _ (envelope x), mul_assoc, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (hc x) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hd x) (abs_nonneg _))

lemma bounded_T (i k : ℕ) : Bounded (iteratedDeriv i (T k)) := by
  induction i generalizing k with
  | zero =>
    rw [iteratedDeriv_zero]
    obtain ⟨v, hv, sv, bv⟩ := term_bound k
    refine ⟨∑' n, v n, tsum_nonneg hv, fun x => ?_⟩
    rw [T, abs_of_nonneg (tsum_nonneg (fun n => (term_pos k n x).le)), ← tsum_mul_right]
    exact (term_summable k x).tsum_le_tsum (fun n => bv n x) (sv.mul_right _)
  | succ i ih =>
    rw [iteratedDeriv_succ', deriv_T]
    exact bounded_combo _ _ _ _ _ (ih _) (ih _)

lemma thetaB_eq : thetaB = fun x => 4 * T 2 x - 6 * T 1 x := by
  funext x
  unfold thetaB T
  rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_sub
    ((term_summable 2 x).mul_left _) ((term_summable 1 x).mul_left _)]
  apply tsum_congr
  intro n
  unfold term u
  ring

lemma deriv2_T (x : ℝ) :
    iteratedDeriv 2 (T 0) x = thetaB x + 1/4 * T 0 x := by
  rw [iteratedDeriv_succ', iteratedDeriv_one, deriv_T, thetaB_eq,
    (((hasDerivAt_T 0 x).const_mul _).fun_sub ((hasDerivAt_T 1 x).const_mul _)).deriv]
  norm_num
  ring

open HurwitzZeta

lemma T_zero_eq (x : ℝ) :
    2 * T 0 x = exp (x/2) * (evenKernel 0 (exp (2*x)) - 1) := by
  have e : HasSum (fun n : ℕ => 2 * exp (-u n x)) (evenKernel 0 (exp (2*x)) - 1) := by
    rw [evenKernel_eq_cosKernel_of_zero]
    simpa [u] using hasSum_nat_cosKernel₀ 0 (exp_pos (2*x))
  rw [← e.tsum_eq, T, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun n => by unfold term; ring

def A (x : ℝ) : ℝ := 2 * T 0 x + exp (x/2)

lemma A_eq (x : ℝ) : A x = exp (x/2) * evenKernel 0 (exp (2*x)) := by
  rw [A, T_zero_eq]
  ring

lemma A_even (x : ℝ) : A (-x) = A x := by
  rw [A_eq, A_eq, evenKernel_functional_equation, ← evenKernel_eq_cosKernel_of_zero,
    ← exp_mul, one_div, one_div, one_div, ← exp_neg, ← exp_neg, ← mul_assoc, ← exp_add]
  ring_nf

lemma deriv2_A (x : ℝ) :
    iteratedDeriv 2 A x = 2 * thetaB x + 1/4 * A x := by
  have hd y := ((hasDerivAt_id' y).div_const 2).exp
  have e : iteratedDeriv 2 (fun y => exp (y/2)) x = exp (x/2) * (1/2) * (1/2) := by
    rw [iteratedDeriv_succ', iteratedDeriv_one, funext fun y => (hd y).deriv]
    exact ((hd x).mul_const _).deriv
  have d := (contDiff_infty.mp (contDiff_T 0) 2).contDiffAt (x := x)
  rw [show A = (fun x => 2 * T 0 x) + (fun x => exp (x/2)) from rfl,
    iteratedDeriv_add (contDiffAt_const.mul d) (by fun_prop),
    iteratedDeriv_const_mul _ d, deriv2_T, e, Pi.add_apply]
  ring

end ThetaAux

open ThetaAux

lemma thetaB_even (x : ℝ) : thetaB (-x) = thetaB x := by
  have e := iteratedDeriv_comp_neg 2 A x
  rw [funext A_even, deriv2_A, deriv2_A, A_even] at e
  norm_num at e
  linarith

lemma thetaB_smooth : ContDiff ℝ ∞ thetaB := by
  rw [thetaB_eq]
  exact (contDiff_const.mul (contDiff_T 2)).sub (contDiff_const.mul (contDiff_T 1))

lemma thetaB_decay (i : ℕ) :
    ∃ C : ℝ, ∀ x, |iteratedDeriv i thetaB x| ≤ C * exp (-exp (2*|x|)) := by
  have b : Bounded (iteratedDeriv i thetaB) := by
    rw [thetaB_eq]
    exact bounded_combo _ _ _ _ _ (bounded_T _ _) (bounded_T _ _)
  obtain ⟨C, hC, hc⟩ := b
  refine ⟨C, fun x => ?_⟩
  have e : |iteratedDeriv i thetaB x| = |iteratedDeriv i thetaB (|x|)| := by
    cases abs_choice x with
    | inl h => rw [h]
    | inr h =>
      have d := iteratedDeriv_comp_neg i thetaB x
      rw [funext thetaB_even] at d
      simp [h, d]
  rw [e]
  refine (hc _).trans (mul_le_mul_of_nonneg_left ?_ hC)
  apply exp_le_exp_of_le
  linarith [abs_nonneg x]

lemma thetaB_pos (x : ℝ) : 0 < thetaB x := by
  wlog hx : 0 ≤ x
  · rw [← thetaB_even]
    exact this _ (by linarith)
  simp only [thetaB_eq, T]
  rw [← tsum_mul_left, ← tsum_mul_left]
  have h1 := (term_summable 2 x).mul_left 4
  have h2 := (term_summable 1 x).mul_left 6
  have pos n : 0 < 4 * term 2 n x - 6 * term 1 n x := by
    have hu : 2 ≤ u n x :=
      two_le_pi.trans ((le_mul_of_one_le_right pi_pos.le (one_le_pow₀ (by simp))).trans
        (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by positivity))))
    apply (mul_pos (show 0 < 4 * u n x - 6 by linarith) (term_pos 1 n x)).trans_eq
    unfold term
    ring
  rw [← h1.tsum_sub h2]
  exact (h1.sub h2).tsum_pos (fun n => (pos n).le) _ (pos 0)

end OAI.NumberTheory.Langlands.ArithmeticIntersections
