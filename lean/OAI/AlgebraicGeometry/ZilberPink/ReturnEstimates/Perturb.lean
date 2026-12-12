module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Mass
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Persistence estimate for polynomials

As in PeriodBounds.ReturnBounds.Heights.GapTransfer (wiggle), Arith.AlgHeight.Mv (norm_aeval_le)
and Schanuel.PolynomialGap.Branch (transport),
including modifications.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Real MvPolynomial

variable {ι : Type} [Fintype ι] {x y : ι → ℂ} {d h : ℝ} {p : MvPolynomial ι ℂ}

lemma Load.norm_bound (hx : Load x d h) : ‖x‖ ≤ exp (d*h) :=
  (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr hx.norm_le

lemma Load.near (hx : Load x d d) (hd : 4 ≤ d) (hy : dist y x ≤ 1) :
    ‖y‖ ≤ exp (d^3) := by
  rw [← dist_zero_right]
  refine (dist_triangle _ x _).trans ?_
  rw [dist_zero_right]
  scl only [hx.norm_bound,hd,hy]

namespace Mass

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

private lemma l1 (hp : Mass d h p) :
    ‖p‖ ≤ exp (Nat.card ι*d + d*h) := by
  rw [norm_eq_sum,exp_add]
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hp.load.norm_le i)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (OAI.NumberTheory.Transcendence.Arith.card_support_exp hp.deg) (exp_pos _).le

private lemma l1_scaled (hp : Mass d d p) (hd : 4 ≤ d) (hi : Nat.card ι ≤ d) :
    ‖p‖ * exp (d^3) ^ p.totalDegree ≤ exp (d^7) := by
  scl only [hp.l1,hp.deg,hi,hd]

lemma eval_bound (hp : Mass d d p) (hd : 4 ≤ d) (hi : Nat.card ι ≤ d)
    (hx : ‖x‖ ≤ exp (d^3)) :
    ‖eval x p‖ ≤ exp (d^7) := by
  refine (norm_eval_le_pow (one_le_exp ?_) (fun i => (norm_le_pi_norm x i).trans hx) p).trans ?_
  · positivity
  · exact hp.l1_scaled hd hi

lemma gap (hp : Mass d d p) (hd : 4 ≤ d) (hi : Nat.card ι ≤ d)
    (hx : Load x d d) (nz : eval x p ≠ 0) :
    exp (-(d^7)) ≤ ‖eval x p‖ :=
  le_trans (by scl only [hd,hi]) ((hp.eval_cost hx).le_norm nz)

lemma persist (hp : Mass d d p) (hd : 4 ≤ d) (hi : Nat.card ι ≤ d)
    (hx : Load x d d) (nz : eval x p ≠ 0) (hy : dist y x ≤ exp (-(d^10))) :
    exp (-(d^8)) ≤ ‖eval y p‖ := by
  have err : ‖eval x p - eval y p‖ ≤ exp (-(d^8)) := by
    have b {z} (hz : dist z x ≤ 1) (i) :=
      (norm_le_pi_norm z i).trans (hx.near hd hz)
    refine (norm_eval_sub_le_pow (one_le_exp ?_) (exp_pos (-(d^10))).le
      (b (by simp)) (b (hy.trans (by scl only [hd]))) ?_ le_rfl).trans ?_
    · positivity
    · intro i
      rw [← dist_eq_norm, dist_comm]
      exact (dist_le_pi_dist _ _ _).trans hy
    · rw [mul_left_comm ‖p‖]
      have small : ‖p‖ * exp (d^3) ^ (p.totalDegree - 1) ≤ exp (d^7) := by
        have hb : 1 ≤ exp (d^3) := one_le_exp (by positivity)
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (Nat.sub_le ..))
          (norm_nonneg _)).trans (hp.l1_scaled hd hi)
      refine (mul_le_mul_of_nonneg_right (mul_le_mul hp.deg small (by positivity) hp.nonneg)
        (exp_pos _).le).trans ?_
      scl only [hd]
  have twice : exp (-(d^8)) + exp (-(d^8)) ≤ exp (-(d^7)) := by scl only [hd]
  linarith only [hp.gap hd hi hx nz,err,twice,norm_sub_norm_le (eval x p) (eval y p)]

end Mass
end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
