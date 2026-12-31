module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Arena
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.PolyBound
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp

/-!
# Uniform Hensel

`hensel P x` is the distinguished root for a valid start at x.
A family with a uniform margin yields an analytic family.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open Filter Topology

open Polynomial

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {P : K[X]} {x y z : K} {d r : ℝ}

private def step (P : K[X]) (x y : K) : K :=
  y - P.eval y / (derivative P).eval x

def hensel (P : K[X]) (x : K) : K :=
  limUnder atTop (fun n => (step P x)^[n] x)

namespace HenselData

variable (h : HenselData P x d r)
include h

omit [IsUltrametricDist K] in
lemma bound : PolyBound P 1 := h.coeff

omit [IsUltrametricDist K] in
lemma pos : 0 < d := h.nonneg.trans_lt h.strict

lemma small : d ≤ 1 := h.deriv.trans (h.bound.deriv.eval h.norm_le)

omit [IsUltrametricDist K] in
private lemma nz : (derivative P).eval x ≠ 0 :=
  norm_pos_iff.mp (h.pos.trans_le h.deriv)

lemma norm_le_of_dist (hy : dist y x ≤ r) : ‖y‖ ≤ 1 :=
  Ultra.via (hy.trans (h.strict.le.trans h.small)) h.norm_le

lemma norm_deriv (hy : dist y x ≤ r) :
    ‖(derivative P).eval y‖ = ‖(derivative P).eval x‖ := by
  apply Ultra.norm_eq
  have H := h.bound.deriv.dist_eval (h.norm_le_of_dist hy) h.norm_le
  rw [one_mul] at H
  exact ((H.trans hy).trans_lt h.strict).trans_le h.deriv

lemma dist_eval (hy : dist y x ≤ r) (hz : dist z x ≤ r) :
    dist (P.eval y) (P.eval z) = ‖(derivative P).eval x‖ * dist y z := by
  rw [← h.norm_deriv hz]
  apply h.bound.dist_eval_eq (h.norm_le_of_dist hy) (h.norm_le_of_dist hz)
  rw [one_mul, h.norm_deriv hz]
  exact (Ultra.trans hy ((dist_comm ..).trans_le hz)).trans_lt (h.strict.trans_le h.deriv)

private lemma dist_step (hy : dist y x ≤ r) (hz : dist z x ≤ r) :
    dist (step P x y) (step P x z) ≤ r / d * dist y z := by
  rw [dist_eq_norm, show step P x y - step P x z =
      -((P.eval y - P.eval z - (derivative P).eval x * (y - z)) / (derivative P).eval x) by
        unfold step; field_simp [h.nz]; ring,
    norm_neg, norm_div, div_mul_eq_mul_div]
  have ht := h.bound.taylor_center h.norm_le (h.strict.le.trans h.small) hy hz
  rw [one_mul] at ht
  exact div_le_div₀ (mul_nonneg h.nonneg dist_nonneg) ht h.pos h.deriv

private lemma step_mem (hy : dist y x ≤ r) : dist (step P x y) x ≤ r := by
  have hx : dist (step P x x) x ≤ r := by
    rw [step, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, norm_div]
    exact (div_le_iff₀ (h.pos.trans_le h.deriv)).mpr
      (h.error.trans (mul_le_mul_of_nonneg_left h.deriv h.nonneg))
  refine Ultra.trans ((h.dist_step hy (show dist x x ≤ r by simpa using h.nonneg)).trans ?_) hx
  simpa using mul_le_mul ((div_lt_one h.pos).mpr h.strict).le hy dist_nonneg zero_le_one

variable [CompleteSpace K]

private lemma spec : dist (hensel P x) x ≤ r ∧
    step P x (hensel P x) = hensel P x ∧
    Tendsto (fun n => (step P x)^[n] x) atTop (𝓝 (hensel P x)) := by
  have hm : Set.MapsTo (step P x) (Metric.closedBall x r) (Metric.closedBall x r) :=
    fun _ hy => h.step_mem hy
  have hc : ContractingWith ⟨r / d, div_nonneg h.nonneg h.pos.le⟩
      (hm.restrict (step P x) _ _) :=
    ⟨(div_lt_one h.pos).mpr h.strict, LipschitzWith.of_dist_le_mul
      (fun y z => h.dist_step y.2 z.2)⟩
  obtain ⟨y, hy, he, ht, _⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hm hc (Metric.mem_closedBall_self h.nonneg)
    (edist_ne_top _ _)
  rw [hensel, ht.limUnder_eq]
  exact ⟨hy, he, ht⟩

lemma close : dist (hensel P x) x ≤ r := h.spec.1

lemma equation : P.eval (hensel P x) = 0 := by
  have := h.spec.2.1
  rwa [step, sub_eq_self, div_eq_zero_iff, or_iff_left h.nz] at this

lemma unique (hy : dist y x ≤ r) (he : P.eval y = 0) : y = hensel P x := by
  have hd := h.dist_eval hy h.close
  rw [he, h.equation, dist_self] at hd
  exact dist_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left (norm_ne_zero_iff.mpr h.nz))

private lemma approx (n : ℕ) :
    dist ((step P x)^[n] x) (hensel P x) ≤ (r / d)^n * r := by
  suffices dist ((step P x)^[n] x) x ≤ r ∧
    dist ((step P x)^[n] x) (hensel P x) ≤ (r / d)^n * r from this.2
  induction n with
  | zero => simpa [h.nonneg, dist_comm x] using h.close
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    refine ⟨h.step_mem ih.1, ?_⟩
    nth_rw 1 [← h.spec.2.1]
    exact (h.dist_step ih.1 h.close).trans
      (mul_le_mul_of_nonneg_left ih.2 (div_nonneg h.nonneg h.pos.le))

lemma mem {E : Subfield K} (hc : IsClosed (E : Set K))
    (hp : ∀ i, P.coeff i ∈ E) (hx : x ∈ E) : hensel P x ∈ E := by
  have eval (Q : K[X]) (hq : ∀ i, Q.coeff i ∈ E) (z : K) (hz : z ∈ E) : Q.eval z ∈ E := by
    rw [eval_eq_sum_range]
    exact sum_mem (fun _ _ => E.mul_mem (hq _) (E.pow_mem hz _))
  refine hc.mem_of_tendsto h.spec.2.2 (.of_forall fun n => ?_)
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine E.sub_mem ih (E.div_mem (eval _ hp _ ih) (eval _ (fun i => ?_) _ hx))
    rw [coeff_derivative]
    exact E.mul_mem (hp _) (by simpa using natCast_mem E (i + 1))

end HenselData

namespace Arena

variable {Ω : Type*} (A : Arena K Ω)
variable {P : Ω → K[X]} {n : ℕ} {f : Ω → K}

omit [IsUltrametricDist K] in
lemma reg_eval (hP : ∀ i, A.Reg (fun t => (P t).coeff i)) (hn : ∀ t, (P t).natDegree ≤ n)
    (hf : A.Reg f) : A.Reg (fun t => (P t).eval (f t)) := by
  have e t := eval_eq_sum_range' (Nat.lt_succ_of_le (hn t)) (f t)
  simp_rw [e]
  exact A.sum fun i _ => A.mul (hP i) (A.pow hf _)

variable [CompleteSpace K]

lemma reg_hensel (hP : ∀ i, A.Reg (fun t => (P t).coeff i)) (hn : ∀ t, (P t).natDegree ≤ n)
    (hf : A.Reg f) (h : ∀ t, HenselData (P t) (f t) d r) :
    A.Reg (fun t => hensel (P t) (f t)) := by
  cases isEmpty_or_nonempty Ω with
  | inl hem => convert A.const 0
  | inr he =>
    obtain ⟨w⟩ := he
    have hd := (h w).pos
    refine A.approx (fun ε hε => ?_)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (r / d)^m * r < ε := by
      have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (h w).nonneg hd.le) ((div_lt_one hd).mpr (h w).strict)).mul_const r
      rw [zero_mul] at ht
      exact (ht.eventually (gt_mem_nhds hε)).exists
    refine ⟨fun t => (step (P t) (f t))^[m] (f t), ?_,
      fun t => (dist_comm ..).trans_le (((h t).approx m).trans hm.le)⟩
    clear hm
    induction m with
    | zero => exact hf
    | succ m ih =>
      simp only [Function.iterate_succ_apply']
      refine A.sub ih (A.div (A.reg_eval hP hn ih)
        (A.reg_eval (n := n) ?_ ?_ hf) hd (fun t => (h t).deriv))
      · intro i
        simp only [coeff_derivative]
        exact A.mul (hP _) (A.const _)
      · exact fun t => (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hn t))

open Study

lemma reg_hensel_baseEval {F : Polynomial K[X]} {g : Ω → K} (hg : A.Reg g)
    (hf : A.Reg f) (h : ∀ t, HenselData (baseEval F (g t)) (f t) d r) :
    A.Reg (fun t => hensel (baseEval F (g t)) (f t)) := by
  refine A.reg_hensel ?_ (fun _ => natDegree_map_le) hf h
  intro i
  simp only [baseEval, coeff_map, coe_evalRingHom]
  exact A.poly_eval hg _

end Arena

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
