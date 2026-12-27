module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Cauchy's coefficient bound for polynomial quotients. -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Polynomial Filter Topology
namespace BSD.P2.Collision

lemma deriv_coeff (f : ℂ[X]) (n : ℕ) :
    iteratedDeriv n (fun z => f.eval z) 0 = n.factorial * f.coeff n := by
  induction n generalizing f with
  | zero => simp [coeff_zero_eq_eval_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ',show deriv (fun z => f.eval z) = (fun z => (derivative f).eval z) from
       _root_.funext fun _ => f.deriv,
      ih,coeff_derivative,Nat.factorial_succ]
    push_cast
    ring

public lemma cauchy_quotient {q f g : ℂ[X]} {k n : ℕ} {M r : ℝ}
    (hr : 0 < r) (hq : X^k ∣ f-g*q) (hg : ∀ z, ‖z‖ ≤ r → g.eval z ≠ 0)
    (hb : ∀ z, ‖z‖ = r → ‖f.eval z‖ / ‖g.eval z‖ ≤ M) (hn : n < k) :
    ‖q.coeff n‖ * r^n ≤ M := by
  let u (z) := f.eval z / g.eval z
  have pol (p : ℂ[X]) (z) : AnalyticAt ℂ (fun w => p.eval w) z :=
    p.differentiable.analyticAt z
  have hu : AnalyticOnNhd ℂ u (Metric.closedBall 0 r) := fun z hz =>
    (pol _ _).div (pol _ _) (hg _ (by simpa using hz))
  have hu0 := hu (0 : ℂ) (by simpa using hr.le)
  have h : (k : ℕ∞) ≤ analyticOrderAt (u - fun w => q.eval w) 0 := by
    obtain ⟨p,hp⟩ := hq
    have hg0 := hg 0 (by simpa using hr.le)
    rw [natCast_le_analyticOrderAt (hu0.sub (pol _ _))]
    refine ⟨(fun w => p.eval w / g.eval w), (pol _ _).div (pol _ _) hg0, ?_⟩
    filter_upwards [(pol g 0).continuousAt.eventually_ne hg0] with z hz
    simp only [Pi.sub_apply,u,sub_zero,smul_eq_mul]
    have := congrArg (eval z) hp
    simp only [eval_sub,eval_mul,eval_pow,eval_X] at this
    field_simp
    linear_combination this
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hu0.sub (pol _ _))] at h
  have he := h n hn
  rw [iteratedDeriv_sub hu0.contDiffAt (pol q 0).contDiffAt,deriv_coeff,sub_eq_zero] at he
  have ht := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (hu.differentiableOn.diffContOnCl_ball Set.Subset.rfl)
    (fun z hz => by unfold u; rw [norm_div]; exact hb z (by simpa using hz))
  rw [he,norm_mul,Complex.norm_natCast,(le_div_iff₀ (pow_pos hr _)),mul_assoc] at ht
  exact le_of_mul_le_mul_left ht (by positivity)

public lemma cauchy {f : ℂ[X]} {M r : ℝ}
    (hr : 0 < r) (hb : ∀ z, ‖z‖ = r → ‖f.eval z‖ ≤ M) (n : ℕ) :
    ‖f.coeff n‖ * r^n ≤ M :=
  cauchy_quotient (f := f) (g := 1) hr (by simp) (by simp) (by simpa) n.lt_succ_self

public lemma norm_eval_deg {f : ℂ[X]} {z : ℂ} {d : ℕ} (hd : f.natDegree ≤ d)
    {M : ℝ} (hm : ∀ i ≤ d, ‖f.coeff i‖ * ‖z‖ ^ i ≤ M) :
    ‖f.eval z‖ ≤ (d+1 : ℝ)*M := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  apply (norm_sum_le ..).trans
  simpa only [Finset.sum_const, Finset.card_range,nsmul_eq_mul,Nat.cast_succ] using
    Finset.sum_le_sum (s := Finset.range (d+1)) (fun i hi =>
      show ‖f.coeff i * z^i‖ ≤ M by
        rw [norm_mul,norm_pow]
        exact hm i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

open Real

public lemma norm_eval_exp {f : ℂ[X]} {z : ℂ} {d : ℕ} (hd : f.natDegree ≤ d)
    {u M : ℝ} (hm : ∀ i, ‖f.coeff i‖ ≤ M) (hu : 0 ≤ u) (hz : ‖z‖ ≤ exp u) :
    ‖f.eval z‖ ≤ exp (log (d+1) + d*u) * M := by
  rw [exp_add,exp_log (by positivity),mul_assoc,mul_comm _ M,exp_nat_mul]
  apply norm_eval_deg hd
  intro i hi
  have : 0 ≤ M := (norm_nonneg _).trans (hm 0)
  gcongr
  · exact hm i
  · exact (pow_le_pow_left₀ (by positivity) hz i).trans
      (pow_le_pow_right₀ (one_le_exp hu) hi)

end BSD.P2.Collision

end OAI.NumberTheory.BirchSwinnertonDyer
