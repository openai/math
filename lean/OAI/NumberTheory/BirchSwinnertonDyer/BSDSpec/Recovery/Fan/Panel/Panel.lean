module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan.Solve
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.Vandermonde

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan

open MeasureTheory Complex Filter Set FP
open scoped Real Topology
/-!
## A Newton interpolation panel on [0,1]

Uniform exponentially small error by analyticity on radius 5.
For AC cost, we can even build the Vandermonde inverse **exactly**.
-/

namespace Panel
open Metric Polynomial

structure Disk (f : ℂ → ℂ) (M : ℝ) : Prop where
  diff : DifferentiableOn ℂ f (closedBall 0 5)
  bound : ∀ z ∈ closedBall (0 : ℂ) 5, ‖f z‖ ≤ M

private lemma tiny {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖(t:ℂ)‖ ≤ 1 := by
  simpa [abs_of_nonneg ht.1] using ht.2

private lemma small {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (t:ℂ) ∈ closedBall 0 5 :=
  mem_closedBall_zero_iff.mpr ((tiny ht).trans (by norm_num))

variable {f : ℂ → ℂ} {M : ℝ}

/-- Each divided difference on the disk gains 1 bit. -/
private lemma divided (hf : Disk f M) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    Disk (dslope f (a:ℂ)) (M/2) := by
  have near : closedBall (0:ℂ) 5 ∈ 𝓝 (a:ℂ) :=
    mem_of_superset (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.mpr ((tiny ha).trans_lt (by norm_num : (1:ℝ)<5)))) ball_subset_closedBall
  have d := (differentiableOn_dslope near).mpr hf.diff
  refine ⟨d, fun z hz => ?_⟩
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (d.diffContOnCl_ball (Subset.refl _)) ?_ (by rwa [closure_ball _ (by norm_num)])
  rw [frontier_ball _ (by norm_num)]
  intro w hw
  have hw' := mem_sphere_zero_iff_norm.mp hw
  have le : 4 ≤ ‖w - a‖ := (norm_sub_norm_le w (a:ℂ)).trans' (by linarith [tiny ha])
  have v := (norm_sub_le (f w) (f a)).trans
    (add_le_add (hf.bound _ (sphere_subset_closedBall hw)) (hf.bound _ (small ha)))
  rw [← sub_smul_dslope, norm_smul] at v
  linarith [mul_le_mul_of_nonneg_right le (norm_nonneg (dslope f (a:ℂ) w))]

private lemma interp (hf : Disk f M) (x : ℕ → ℝ) (hx : ∀ i, x i ∈ Icc (0:ℝ) 1)
    (n : ℕ) :
    ∃ p : ℂ[X], p.degree < n ∧
      (∀ i < n, p.eval (x i:ℂ) = f (x i)) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ‖p.eval (t:ℂ) - f t‖ ≤ M * ulp n := by
  induction n generalizing f M with
  | zero =>
    refine ⟨0, by simp, by simp, fun t ht => ?_⟩
    simpa using hf.bound _ (small ht)
  | succ n ih =>
    let a := (x n : ℂ)
    obtain ⟨p,hp,he,h⟩ := ih (divided hf (hx n))
    let q := (X - C a) * p + C (f a)
    have eq (z : ℂ) : q.eval z - f z = (z-a) * (p.eval z - dslope f a z) := by
      simp only [q, eval_add, eval_mul, eval_sub, eval_X, eval_C, mul_sub]
      rw [show (z-a) * _ = _ from sub_smul_dslope f a z]
      ring
    refine ⟨q, ?_, ?_, ?_⟩
    · refine (degree_add_le ..).trans_lt (max_lt ?_ (degree_C_le.trans_lt ?_))
      · refine (degree_mul_le ..).trans_lt ?_
        rw [degree_X_sub_C, add_comm, Nat.cast_succ]
        exact WithBot.add_lt_add_right (by simp) hp
      · exact_mod_cast Nat.succ_pos _
    · intro i hi
      rw [← sub_eq_zero, eq]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [he i hi, sub_self, mul_zero]
      · simp [a]
    · intro t ht
      rw [eq, norm_mul]
      have d : ‖(t:ℂ) - a‖ ≤ 1 := by
        rw [show a = x n from rfl, ← ofReal_sub, norm_real, Real.norm_eq_abs]
        exact abs_sub_le_of_nonneg_of_le ht.1 ht.2 (hx n).1 (hx n).2
      refine (mul_le_mul d (h t ht) (norm_nonneg _) zero_le_one).trans ?_
      rw [ulp_succ]; apply le_of_eq; ring

def node (n i : ℕ) : ℝ := ((min i n : ℕ) + 1) / (n + 1 : ℝ)

lemma node_mem (n i) : node n i ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold node; positivity, (div_le_one (by positivity)).mpr (by simp)⟩

def v (n i j : ℕ) : ℂ := (node n i : ℂ)^j

def rule (n : ℕ) (f : ℂ → ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, solveN n (v n) (fun i => f (node n i)) j / (j + 1)

lemma v_det (n : ℕ) : (matN n (v n)).det ≠ 0 := by
  change (Matrix.vandermonde (fun i : Fin n => (node n i : ℂ))).det ≠ 0
  refine Matrix.det_vandermonde_ne_zero_iff.mpr (fun i j h => Fin.ext ?_)
  rw [ofReal_inj, node, node, div_left_inj' (by positivity),
    min_eq_left i.isLt.le, min_eq_left j.isLt.le] at h
  simpa using h

theorem rule_error (hf : Disk f M) (n : ℕ) :
    ‖rule n f - ∫ t : ℝ in 0..1, f t‖ ≤ M * ulp n := by
  obtain ⟨p,hp,he,h⟩ := interp hf (node n) (node_mem n) n
  have ev (z : ℂ) : p.eval z = ∑ j ∈ Finset.range n, p.coeff j * z ^ j := by
    by_cases h0 : p = 0
    · simp [h0]
    rw [degree_eq_natDegree h0] at hp
    exact eval_eq_sum_range' (by exact_mod_cast hp) _
  have id : (∫ t : ℝ in 0..1, p.eval (t:ℂ)) = rule n f := by
    simp_rw [ev]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      simp_rw [intervalIntegral.integral_const_mul, ← ofReal_pow,
        intervalIntegral.integral_ofReal, integral_pow]
      rw [solveN_eq p.coeff (v_det n) _ (Finset.mem_range.mp hj)]
      · simp [div_eq_mul_inv]
      · intro i hi
        rw [← he i hi, ev]
        exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)
    · exact fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← id, ← intervalIntegral.integral_sub]
  · apply (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := M * ulp n) ?_).trans (by simp)
    rw [uIoc_of_le zero_le_one]
    exact fun t ht => h t (Ioc_subset_Icc_self ht)
  · simp_rw [ev]; exact Continuous.intervalIntegrable (by fun_prop) _ _
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact hf.diff.continuousOn.comp' continuous_ofReal.continuousOn (fun _ ht => small ht)

private lemma growth (n : ℕ) : Real.exp n ≤ 2 ^ (2*n) := by
  have h : Real.exp (1/2) ≤ 2 := by
    rw [← inv_inv (Real.exp _), ← Real.exp_neg]
    apply (inv_le_comm₀ (by positivity) (by positivity)).mpr
    linarith [Real.add_one_le_exp (-(1/2))]
  rw [show (n:ℝ) = ((2*n : ℕ):ℝ) * (1/2) by push_cast; ring, Real.exp_nat_mul]
  gcongr

theorem ac {α : Type} [Code α] {g : α → ℂ → ℂ} {b : α → ℕ}
    (he : AC (fun x : α × ℕ × ℕ => g x.1 (node x.2.1 x.2.2))) (hb : F b)
    (hd : ∀ x, Disk (g x) (Real.exp (b x))) :
    AC (fun x => ∫ t : ℝ in 0..1, g x t) := by
  apply AF.limit (g := fun x => rule (x.2 + 2 * b x.1) (g x.1))
  · let B x n i := g x (node n i)
    change AC (fun x : α × ℕ × ℕ => B x.1 x.2.1 x.2.2) at he
    unfold rule
    change AC (fun x : α × ℕ => ∑ j ∈ Finset.range (x.2 + 2 * b x.1),
        solveN (x.2 + 2 * b x.1) (v _) (B x.1 _) j / (j + 1))
    unfold v node
    with_reducible_and_instances fun_prop
  · intro x n
    exact (rule_error (hd x) _).trans
      ((mul_le_mul_of_nonneg_right (growth _) (ulp_pos _).le).trans (pay_bits ..).le)

end Panel
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Fan
