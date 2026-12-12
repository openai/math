module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.TaylorProbes
import all OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerProbes
import OAI.NumberTheory.Transcendence.Arith.Scl

-- Plan.Point.dvd_S


/-!
# Size and divisibility bounds for the probes

We bound the ℓ¹-norm of each row in terms of the degree, the input radius and
the coefficient norm. The row bound controls the cost of taking linear
combinations of columns. At the target, the degree saving of the first probe
at infinity and the large divisor of the second probe give the required gain.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

private lemma column_norm {σ : Type} [Finite σ] (J : ℕ) (p : MvPolynomial σ ℤ) :
    ∑ c : Mon σ J, ‖coeff c.val p‖ ≤ ‖p‖ := by
  classical
  let e : Mon σ J ↪ (σ →₀ ℕ) := ⟨Mon.val, fun _ _ ↦ Mon.ext⟩
  rw [norm_eq_sum_of_support_subset
    (show p.support ⊆ p.support ∪ Finset.univ.map e from Finset.subset_union_left)]
  exact (Finset.sum_map Finset.univ e (fun d ↦ ‖coeff d p‖)).symm.le.trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ ↦ norm_nonneg _)

variable (g : JetAgreement)

private lemma R_nn : 0 ≤ g.R := (Real.exp_pos _).le

private lemma q_norm (a : Bool) : ‖g.plan.q a‖ ≤ exp g.R := by
  cases a
  · rw [show g.plan.q false = 1 from rfl, norm_one]
    exact Real.one_le_exp g.R_nn
  · exact g.norm

variable (T : ℕ)

private lemma row_bound (hT : 0 < T)
    {z : g.σ → ℤ} {r : ℝ} (hr : 0 ≤ r) (hz : ∀ i, |(z i : ℝ)| + 1 ≤ exp r)
    (a : Bool) {A : ℝ} (hA : ((g.plan.q a).totalDegree : ℝ) ≤ A * g.K) (b : g.Row T) :
    ∑ c, ‖g.full T z a b c‖ ≤
      exp (T * g.R + ((A + g.rate a + g.margin / 2) * g.K * T) * r) := by
  obtain ⟨a', i⟩ := b
  simp only [full, Plan.S, Matrix.of_apply]
  by_cases ha : a' = a
  swap
  · simp only [ite_eq_right ha, norm_zero, Finset.sum_const_zero]
    exact (Real.exp_pos _).le
  subst a'
  simp only [↓reduceIte]
  let t := T - 2 * g.depth T
  have ht : t ≤ T := Nat.sub_le ..
  refine (column_norm ..).trans ((norm_translate_le hr hz _).trans ?_)
  rw [Real.exp_add]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hr))
    (Real.exp_pos _).le (Real.exp_pos _).le
  · refine (norm_mul_le ..).trans ?_
    rw [norm_monomial, norm_one, mul_one, Real.exp_nat_mul]
    exact (norm_pow_le _ t).trans ((pow_le_pow_left₀ (norm_nonneg _) (g.q_norm a) t).trans
      (pow_le_pow_right₀ (Real.one_le_exp g.R_nn) ht))
  · refine (Nat.cast_le.mpr ((totalDegree_mul ..).trans (add_le_add
      ((totalDegree_pow ..).trans (Nat.mul_le_mul_right _ ht))
      ((totalDegree_monomial_le ..).trans i.le)))).trans ?_
    rw [Nat.cast_add, Nat.cast_mul]
    linear_combination (T : ℝ) * hA + g.L_le T hT a

private lemma target_bound (hT : 0 < T)
    (a : Bool) {A : ℝ} (hA : ((g.plan.q a).totalDegree : ℝ) ≤ A * g.K) (hAC : A ≤ g.C)
    (b : g.Row T) (c : g.Deep T) :
    |(g.full T g.z₀ a b c : ℝ)| ≤ exp ((A + g.rate a + g.margin) * T * g.H) := by
  have := g.K_pos
  have := g.H_pos
  have hz (i) : |(g.z₀ i : ℝ)| + 1 ≤ exp (g.H / g.K + 2) := by
    rw [Real.exp_add]
    linear_combination g.small i + Real.one_le_exp (div_nonneg g.H_pos.le g.K_pos.le)
      + exp (g.H / g.K) * Real.add_one_le_exp 2
  rw [← Int.norm_eq_abs]
  refine (Finset.single_le_sum (f := fun c ↦ ‖g.full T g.z₀ a b c‖) (by intros; positivity)
    (Finset.mem_univ c)).trans ((g.row_bound T hT (by positivity) hz a hA b).trans
      (Real.exp_le_exp.mpr ?_))
  have he : g.R + 2 * (A + g.rate a + g.margin / 2) * g.K ≤ g.margin / 2 * g.H := by
    scl unfold [margin] only [hAC, g.rate_le a, g.hC, g.CK_order, g.KR_order, g.R_size, g.H_big]
  linear_combination (T : ℝ) * he +
    (A + g.rate a + g.margin / 2) * (T : ℝ) * div_mul_cancel₀ g.H g.K_pos.ne'

/-- Helper rows are much smaller. -/
public lemma tiny (hT : 0 < T) {z : g.σ → ℤ}
    (hz : ∀ i, |(z i : ℝ)| ≤ exp (exp (-390 * g.size) * g.height))
    (a : Bool) (b : g.Row T) :
    ∑ c, ‖g.full T z a b c‖ ≤ exp (exp (-300 * g.size) * T * g.height) := by
  have := g.height_pos
  have hz' (i) : |(z i : ℝ)| + 1 ≤ exp (exp (-390 * g.size) * g.height + 1) := by
    rw [Real.exp_add]
    linear_combination hz i + Real.one_le_exp (show 0 ≤ exp (-390 * g.size) * g.height
      by positivity) + exp (exp (-390 * g.size) * g.height) * Real.add_one_le_exp 1
  refine (g.row_bound T hT (by positivity) hz' a (g.q_deg a) b).trans (Real.exp_le_exp.mpr ?_)
  scl unfold [margin] only [hT, g.rate_le a, g.hC, g.CK_order, g.KR_order, g.R_size, g.height_big]

public lemma small_target (hT : 0 < T) (a : Bool) (b : g.Row T) (c : g.Deep T) :
    |(g.full T g.z₀ a b c : ℝ)| ≤ exp (3 * T * g.height) := by
  refine (g.target_bound T hT a (g.q_deg a) le_rfl b c).trans (Real.exp_le_exp.mpr ?_)
  have hm : g.margin ≤ 10 * g.C := by scl unfold [margin] only [g.hC]
  unfold height
  have := g.H_pos
  linear_combination (T : ℝ) * g.H * (g.rate_le a + hm)

/-- Gain via first probe at infinity and second probe at finite places. -/
public lemma gain (hT : 0 < T) :
    ∃ (e : ℝ) (d : ℤ), d ≠ 0 ∧
      (∀ b c, |(g.full T g.z₀ false b c : ℝ)| ≤ exp e) ∧
      (∀ b c, d ∣ g.full T g.z₀ true b c) ∧
      e + g.scale.zeta * T * g.height ≤ log |(d : ℝ)| := by
  refine ⟨_, eval g.z₀ g.m₀ ^ (T - 3 * g.depth T), pow_ne_zero _ g.nonvanishing,
    g.target_bound T hT false ?_ g.C_pos.le,
    Plan.Point.dvd_S g.plan T _ _ true, ?_⟩
  · rw [show g.plan.q false = 1 from rfl, totalDegree_one, Nat.cast_zero, zero_mul]
  rw [Int.cast_pow, abs_pow, Real.log_pow, g.value, Nat.cast_sub (g.three_depth_le T),
    Nat.cast_mul, Nat.cast_ofNat, rate, zero_add]
  have hcharge : 3 * (g.depth T : ℝ) * g.d * g.H + g.scale.zeta * T * g.height ≤
      2 * g.margin * T * g.H := by
    scl unfold [margin, OAI.NumberTheory.ABC.Scale.zeta, OAI.NumberTheory.ABC.Scale.rho, height] only
      [hT, g.depth_le T, g.scale_S, g.hd', g.hC, g.H_pos]
  linear_combination hcharge + (T : ℝ) * g.H * g.low_plus

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
