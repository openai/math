module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.CongruentLabels
public import OAI.NumberTheory.EffectiveVojta.Obstruction.TaylorProbes
import OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeBounds
import OAI.NumberTheory.EffectiveVojta.Obstruction.TaylorTranslation
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Simulating the target probes

At each helper we transform both probe matrices by the same change of columns.
Modulo the prescribed prime power, this translates and truncates the Taylor
expansions to agree with those at the target.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels

open Real (exp log)
open MvPolynomial OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

variable {g : JetAgreement} (v : g.Labels) (T : ℕ)

private lemma prec_le : (v.params.prec T : ℝ) ≤ exp (-10 * g.size) * T :=
  Nat.floor_le (by positivity)

private lemma room : g.shallow T + v.params.prec T ≤ g.depth T := by
  have := g.rho_pos
  apply Nat.le_floor
  rw [Nat.cast_add]
  refine (add_le_add (Nat.floor_le (by positivity)) (v.prec_le T)).trans ?_
  rw [two_mul, add_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold OAI.NumberTheory.ABC.Scale.rho
  rw [g.scale_S]
  scl only [g.hC, g.CK_order.trans g.K_size]

private lemma mixed_tiny (hT : 0 < T) {i} (hi : i ≠ v.star)
    (M : Matrix (g.Deep T) (g.Col T) ℤ)
    (hM : ∀ j k, |M j k| ≤ (v.prime i : ℤ) ^ v.params.prec T)
    (a : Bool) (b : g.Row T) (c : g.Col T) :
    |((g.full T (v.z i) a * M) b c : ℝ)| ≤ exp (exp (-160 * g.size) * T * g.height) := by
  have hp : (0 : ℝ) < v.prime i := Nat.cast_pos.mpr (v.prime_prime i).pos
  have hb (j) : ‖M j c‖ ≤ exp (v.params.prec T * log (v.prime i)) := by
    rw [Int.norm_eq_abs, Real.exp_nat_mul, Real.exp_log hp]
    exact_mod_cast hM j c
  rw [← Int.norm_eq_abs, Matrix.mul_apply]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun j _ ↦
    (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (hb j) (norm_nonneg _))).trans ?_)
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (g.tiny T hT (v.tiny i hi) a b)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  scl only [hT, g.size_large, g.height_pos, v.prec_le T, v.prime_hi i]

/-- Column mixing makes both probes simulate the target probes, while remaining tiny. -/
public theorem simulate (hT : 0 < T) {i} (hi : i ≠ v.star) :
    ∃ M : Matrix (g.Deep T) (g.Col T) ℤ,
      (∀ a b c, |((g.full T (v.z i) a * M) b c : ℝ)| ≤
        exp (exp (-160 * g.size) * T * g.height)) ∧
      ∀ a b c, (g.full T (v.z i) a * M) b c ≡
        g.full T g.z₀ a b (g.inc T c) [ZMOD (v.prime i : ℤ) ^ v.params.prec T] := by
  have ha (t) : (v.prime i : ℤ) ∣ (g.z₀ - v.z i) t := by
    rw [Pi.sub_apply, dvd_sub_comm]
    exact (dvd_pow_self _ (NeZero.ne g.s)).trans (v.sim i t)
  obtain ⟨M, hM, hp⟩ := Probe.shift_matrix (v.room T)
    (Nat.cast_pos.mpr (v.prime_prime i).pos) ha
  refine ⟨M, v.mixed_tiny T hT hi M hM, fun a b c ↦ ?_⟩
  by_cases h : b.1 = a
  · simp only [Matrix.mul_apply, full, Plan.S, Matrix.of_apply, ite_eq_left h]
    refine (hp _ _).trans ?_
    rw [translate_translate, sub_add_cancel]
    rfl
  · simp only [Matrix.mul_apply, full, Plan.S, Matrix.of_apply, ite_eq_right h, zero_mul,
      Finset.sum_const_zero]
    rfl

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement.Labels
