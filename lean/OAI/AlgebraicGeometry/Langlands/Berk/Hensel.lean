module

public import OAI.AlgebraicGeometry.Langlands.AffinoidPowerBoundedness
public import Mathlib.Algebra.Polynomial.Monic
import OAI.ArithmeticGeometry.Langlands.NA.Ultra
import OAI.AlgebraicGeometry.Langlands.Affinoid.TateAffinoid
import Mathlib.Topology.MetricSpace.Contracting

/-! # A small Hensel argument in an affinoid -/

@[expose] public section

noncomputable section
open Set Filter Topology OAI.AlgebraicGeometry.Langlands.Affinoid

namespace OAI.AlgebraicGeometry.Langlands.Berk

open ArithmeticGeometry.Langlands

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A]

open Polynomial

private theorem small_sum {R ι : Type} [NormedCommRing R] [NormOneClass R]
    [IsUltrametricDist R] [CompleteSpace R] [Fintype ι]
    (n : ι → ℕ) (a : ι → R) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (ha : ∀ i, ‖a i‖ ≤ r) :
    ∃ x : R, ‖x‖ ≤ 1 ∧ ∑ i, a i*x^(n i) = x := by
  let S := {x : R | ‖x‖ ≤ 1}
  have : CompleteSpace S := (isClosed_le continuous_norm continuous_const).completeSpace_coe
  have hn (x : S) (m : ℕ) : ‖x.val ^ m‖ ≤ 1 :=
    (norm_pow_le ..).trans (pow_le_one₀ (norm_nonneg _) x.property)
  let f (x : S) : S := ⟨∑ i, a i*x.val^(n i),
    NA.sum_le zero_le_one (fun i _ => (norm_mul_le ..).trans
      ((mul_le_of_le_one_left (norm_nonneg _) ((ha i).trans hr'.le)).trans (hn x _)))⟩
  have hf : ContractingWith ⟨r,hr⟩ f := by
    refine ⟨hr',LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq,dist_eq_norm,Subtype.dist_eq,dist_eq_norm]
    have hpow (m : ℕ) : ‖x.val^m-y.val^m‖ ≤ ‖x.val-y.val‖ := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ,pow_succ]
        refine NA.sub_trans_le (y := x.val^m*y.val) ?_ ?_
        · rw [← mul_sub]
          exact (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (hn ..))
        · rw [← sub_mul]
          exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) y.property).trans ih)
    simp only [f,← Finset.sum_sub_distrib,← mul_sub]
    exact NA.sum_le (by positivity) (fun i _ => (norm_mul_le ..).trans
      (mul_le_mul (ha i) (hpow _) (norm_nonneg _) hr))
  obtain ⟨x,hx,_⟩ := hf.exists_fixedPoint ⟨0,by simp [S]⟩ (edist_ne_top _ _)
  exact ⟨x,x.property,congrArg Subtype.val hx⟩

theorem small_fixed (q : Polynomial A) {c : K} (hc : 0 < ‖c‖) (hc' : ‖c‖ < 1)
    (hq : ∀ y : Berk A, ∀ i, y (q.coeff i) ≤ ‖c‖) :
    ∃ x, q.eval x = x ∧ ∀ y : Berk A, y x ≤ 1 := by
  let n := q.natDegree+1
  let b (i : Fin n) := c⁻¹ • q.coeff i
  have hb (i) : PowerBounded (b i) := by
    refine (powerBounded_iff K _).mpr fun y => ?_
    unfold b
    rw [Algebra.smul_def,map_mul,apply_algebraMap K,norm_inv,← div_eq_inv_mul,div_le_one hc]
    exact hq y i
  let f := TateAlg.eval K b hb
  obtain ⟨x,hx,he⟩ := small_sum (Fin.val (n := n))
    (fun i => c • TateAlg.X (A := K) i) hc.le hc' (by simp [norm_smul])
  refine ⟨f x, ?_,fun y => ((map f y).le_norm x).trans hx⟩
  rw [eval_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  simpa [f,b,smul_smul,norm_pos_iff.mp hc,n] using congrArg f he

private theorem coeff_scaled {R : Type} [CommRing R] (p : Polynomial R) (z : R) (i : ℕ) :
    (p.comp (C z * X)).coeff i = p.coeff i * z^i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,hp,hq,coeff_add,add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,pow_comp,X_comp,C_comp,mul_pow,← mul_assoc,
      ← map_pow,← map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · subst n; rfl
    · rw [zero_mul]

theorem weighted_fixed (p : Polynomial A) {c r : K}
    (hc : 0 < ‖c‖) (hc' : ‖c‖ < 1) (hr : 0 < ‖r‖)
    (hp : ∀ y : Berk A, ∀ i, y (p.coeff i) * ‖r‖^i ≤ ‖r‖*‖c‖) :
    ∃ x, p.eval x = x ∧ ∀ y : Berk A, y x ≤ ‖r‖ := by
  let f := algebraMap K A
  obtain ⟨x,hx,h⟩ := small_fixed (C (f r⁻¹) * p.comp (C (f r)*X)) hc hc' (by
    intro y i
    rw [coeff_C_mul,coeff_scaled,map_mul,map_mul,map_pow]
    simp only [f,apply_algebraMap,norm_inv]
    rw [inv_mul_le_iff₀ hr]
    exact hp y i)
  rw [eval_mul,eval_comp,eval_mul,eval_X,eval_C,eval_C] at hx
  refine ⟨f r*x,?_,fun y => ?_⟩
  · conv_rhs => rw [← hx]
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ (norm_pos_iff.mp hr),map_one,one_mul]
  · rw [map_mul,show y (f r) = _ from apply_algebraMap K y r]
    exact mul_le_of_le_one_right (norm_nonneg _) (h y)

end OAI.AlgebraicGeometry.Langlands.Berk
