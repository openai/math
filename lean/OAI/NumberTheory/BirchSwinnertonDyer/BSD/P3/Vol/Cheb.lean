module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.MomentBasic
public import Mathlib.Algebra.Polynomial.Derivative
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic
-- Import-all to unfold Chebyshev.sumZeroes
import all Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Stable polynomial coordinates and interpolation

A polynomial sup bound on a compact interval is suited to Chebyshev
coordinates. We give coordinate bounds and polynomially stable
interpolation, using discrete orthogonality at Chebyshev-Gauss
nodes. The weak Markov-type bound `IsTest.derivative` is included.

The costs of translations, moments of products, etc., will be charged
against log degree; the essential point is to avoid exponential losses
in degree (such as could occur using equally spaced nodes). For
synthesis we need a stable *sequence* of degree-increasing basis
vectors rather than just stable interpolation at each degree.

`PMWeight.iff_cheb` allows synthesis of series from a sequence of
moments with ordinary weights.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Polynomial BSD.Bound

namespace BSD.P3.Vol

open Polynomial.Chebyshev hiding C

private def affine (a b : ℝ) : ℝ[X] :=
  if a < b then C (2/(b-a)) * X + C (-(a+b)/(b-a)) else X - C a

private lemma affine_degree (a b : ℝ) : (affine a b).degree = 1 := by
  rw [affine]
  split
  next h =>
    have := sub_pos.mpr h
    exact degree_linear (by positivity)
  · exact degree_X_sub_C _

private lemma affine_bound {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    |(affine a b).eval x| ≤ 1 := by
  obtain ⟨ha,hb⟩ := hx
  rw [affine]
  split
  next h =>
    rw [eval_add, eval_mul, eval_C, eval_X, eval_C, div_mul_eq_mul_div, ← add_div,
      abs_div, abs_of_pos (sub_pos.mpr h), div_le_one (sub_pos.mpr h), abs_le]
    constructor <;> linarith
  next h => simp [(hb.trans (not_lt.mp h)).antisymm ha]

private def seq (a b : ℝ) : Sequence ℝ where
  elems' n := (T ℝ n).comp (affine a b)
  degree_eq' n := by
    rw [degree_comp (by simp [affine_degree]), affine_degree, mul_one, degree_T]
    simp

/-- Chebyshev basis normalized to the interval. Uses arbitrary
convention if degenerate or empty (still a sequence of tests). -/
public def cheb (a b : ℝ) : Module.Basis ℕ ℝ ℝ[X] :=
  (seq a b).basis (by simp)

private lemma cheb_eq (a b : ℝ) : (cheb a b : ℕ → ℝ[X]) = seq a b := by
  ext n : 1
  simp [cheb]

private lemma cheb_apply (a b : ℝ) (n : ℕ) :
    cheb a b n = (T ℝ n).comp (affine a b) := by
  rw [cheb_eq]
  rfl

variable {a b : ℝ} {p : ℝ[X]} {n : ℕ}

public section

@[simp]
lemma cheb_natDegree (a b : ℝ) (n : ℕ) : (cheb a b n).natDegree = n := by
  simp [cheb_eq]

@[simp]
lemma cheb_zero (a b : ℝ) : cheb a b 0 = 1 := by
  simp [cheb_apply]

lemma cheb_isTest (a b : ℝ) (n : ℕ) : IsTest a b (cheb a b n) := by
  intro x hx
  rw [cheb_apply, eval_comp]
  exact abs_eval_T_real_le_one _ (affine_bound hx)

lemma cheb_repr_support (a b : ℝ) (p : ℝ[X]) :
    (((cheb a b).repr p).support : Set ℕ) ⊆ Set.Iic p.natDegree := by
  rw [← Module.Basis.mem_span_image, cheb_eq, Sequence.span_degreeLE _ (by simp),
    mem_degreeLE]
  exact degree_le_natDegree

lemma cheb_repr_zero (a b : ℝ) (hn : p.natDegree < n) :
    (cheb a b).repr p n = 0 := by
  by_contra h
  exact hn.not_ge (cheb_repr_support a b p (Finsupp.mem_support_iff.mpr h))

lemma cheb_sum_repr (a b : ℝ) (hn : p.natDegree ≤ n) :
    ∑ i : Fin (n+1), (cheb a b).repr p i • cheb a b i = p := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (cheb a b).repr p i • cheb a b i)]
  have h := (cheb a b).linearCombination_repr p
  rw [Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset _ (s := Finset.range (n+1)) ?_ _ (by simp)] at h
  · exact h
  · exact fun _ hi => Finset.mem_range.mpr (Nat.lt_succ_of_le ((cheb_repr_support a b p hi).trans hn))

end

open Real (cos)
open scoped Real

private def cosNode (n i : ℕ) : ℝ := cos ((2*i+1)/(2*(n+1))*π)

/-- The `n+1` Chebyshev-Gauss nodes, transposed to `[a,b]`. -/
public def chebNode (a b : ℝ) (n : ℕ) (i : Fin (n+1)) : ℝ :=
  a + (cosNode n i + 1) / 2 * (b-a)

public lemma chebNode_mem (hab : a ≤ b) (i : Fin (n+1)) :
    chebNode a b n i ∈ Set.Icc a b := by
  rw [chebNode]
  have hlo : -1 ≤ cosNode n i := Real.neg_one_le_cos _
  have hhi : cosNode n i ≤ 1 := Real.cos_le_one _
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (by linarith) (sub_nonneg.mpr hab))
  · have h := mul_le_of_le_one_left (sub_nonneg.mpr hab)
      (show (cosNode n i + 1) / 2 ≤ 1 by linarith)
    linarith

private lemma cheb_eval (hab : a < b) (i : Fin (n+1)) (j : ℕ) :
    (cheb a b j).eval (chebNode a b n i) = (T ℝ j).eval (cosNode n i) := by
  rw [cheb_apply, eval_comp]
  congr 1
  rw [affine, _root_.ite_eq_left hab, eval_add, eval_mul, eval_C, eval_X, eval_C, chebNode]
  have := sub_pos.mpr hab
  field_simp
  ring

private def dual (a b : ℝ) (n : ℕ) (j i : Fin (n+1)) : ℝ :=
  (if j.val = 0 then 1 else 2) / (n+1) * (cheb a b j).eval (chebNode a b n i)

private lemma dual_bound (hab : a ≤ b) (j i : Fin (n+1)) :
    |dual a b n j i| ≤ 2/(n+1) := by
  rw [dual, abs_mul]
  rw [abs_of_nonneg (by split <;> positivity)]
  refine le_trans (mul_le_of_le_one_right (by split <;> positivity)
    (cheb_isTest _ _ _ _ (chebNode_mem hab i))) ?_
  gcongr
  split <;> norm_num

private lemma sumZeroes_eq (n : ℕ) (p : ℝ[X]) :
    sumZeroes (n+1) p = π/(n+1) * ∑ i : Fin (n+1), p.eval (cosNode n i) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => p.eval (cosNode n i))]
  unfold sumZeroes cosNode
  rw [Nat.cast_add, Nat.cast_one]

private lemma dual_pair (hab : a < b) (j k : Fin (n+1)) :
    ∑ i, dual a b n j i * (cheb a b k).eval (chebNode a b n i) = if k = j then 1 else 0 := by
  let p := T ℝ j.val * T ℝ k.val
  have hp : p.degree < 2 * ↑(n+1) := by
    unfold p
    rw [degree_mul, degree_T, degree_T, Int.natAbs_natCast, Int.natAbs_natCast]
    exact_mod_cast (show j.val + k.val < 2 * (n+1) by omega)
  apply mul_left_cancel₀ Real.pi_ne_zero
  calc
    _ = (if j.val = 0 then (1:ℝ) else 2) * sumZeroes (n+1) p := by
      simp_rw [dual, cheb_eval hab, mul_assoc _ (eval _ (T ℝ (j.val:ℤ)))]
      rw [← Finset.mul_sum, sumZeroes_eq]
      simp_rw [p, eval_mul]
      ring
    _ = _ := by
      rw [← integral_eq_sumZeroes (by simp) hp]
      simp_rw [p, eval_mul]
      by_cases h : k = j
      · rw [_root_.ite_eq_left h, h]
        by_cases h0 : j.val = 0
        · rw [_root_.ite_eq_left h0, h0, Nat.cast_zero, integral_eval_T_real_mul_self_measureT_zero]
          ring
        rw [_root_.ite_eq_right h0, integral_T_real_mul_self_measureT_of_ne_zero h0]
        ring
      rw [_root_.ite_eq_right h, integral_eval_T_real_mul_eval_T_real_measureT_of_ne
        (fun e => h (Fin.ext e.symm)), mul_zero, mul_zero]

private lemma repr_eq (hab : a < b) (hn : p.natDegree ≤ n) (j : Fin (n+1)) :
    (cheb a b).repr p j = ∑ i, dual a b n j i * p.eval (chebNode a b n i) := by
  conv_rhs => rw [← cheb_sum_repr a b hn]
  simp_rw [eval_finsetSum, eval_smul, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_left_comm (dual _ _ _ _ _), ← Finset.mul_sum, dual_pair hab]
  simp

private lemma abs_sum_le_two (f : Fin (n+1) → ℝ) (h : ∀ i, |f i| ≤ 2/(n+1)) :
    |∑ i, f i| ≤ 2 := by
  calc
    _ ≤ ∑ _i : Fin (n+1), (2:ℝ)/(n+1) :=
      (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun i _ => h i))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one]
      field_simp

public section

lemma cheb_repr_le (hab : a < b) (hp : IsTest a b p) (m : ℕ) :
    |(cheb a b).repr p m| ≤ 2 := by
  let j : Fin (max p.natDegree m + 1) := ⟨m, by omega⟩
  change |(cheb a b).repr p j| ≤ _
  rw [repr_eq hab (le_max_left ..) j]
  refine abs_sum_le_two _ fun i => ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hp _ (chebNode_mem hab.le i))).trans
    (dual_bound hab.le j i)

/-- Interpolation polynomials dual to evaluation at the Chebyshev-Gauss nodes.
In the degenerate case, the convention still reproduces functions on the interval. -/
def chebDual (a b : ℝ) (n : ℕ) (i : Fin (n+1)) : ℝ[X] :=
  if a < b then ∑ j, dual a b n j i • cheb a b j.val else if i = 0 then 1 else 0

lemma chebDual_natDegree (a b : ℝ) (i : Fin (n+1)) :
    (chebDual a b n i).natDegree ≤ n := by
  rw [chebDual]
  split
  · refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_smul_le ..).trans ?_
    rw [cheb_natDegree]; omega
  · split <;> simp

lemma chebDual_bound (i : Fin (n+1)) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    |(chebDual a b n i).eval x| ≤ 2 := by
  rw [chebDual]
  split
  next h =>
    rw [eval_finsetSum]
    refine abs_sum_le_two _ fun j => ?_
    rw [eval_smul, smul_eq_mul, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cheb_isTest _ _ _ _ hx)).trans
      (dual_bound h.le j i)
  · split <;> norm_num

lemma cheb_interpolate (hab : a < b) (hn : p.natDegree ≤ n) :
    ∑ i, p.eval (chebNode a b n i) • chebDual a b n i = p := by
  conv_rhs => rw [← cheb_sum_repr a b hn]
  simp_rw [chebDual, _root_.ite_eq_left hab, Finset.smul_sum, repr_eq hab hn, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [mul_comm (dual _ _ _ _ _)]

lemma cheb_interpolate_eval (hn : p.natDegree ≤ n) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    (∑ i, p.eval (chebNode a b n i) • chebDual a b n i).eval x = p.eval x := by
  rcases (hx.1.trans hx.2).eq_or_lt with rfl | hab
  · rw [hx.2.antisymm hx.1]
    simp [chebDual, chebNode]
  · rw [cheb_interpolate hab hn]

lemma cheb_derivative (hab : a < b) (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    |(derivative (cheb a b n)).eval x| ≤ 2/(b-a) * n^2 := by
  have h : (derivative (affine a b)).eval x = 2/(b-a) := by
    rw [affine, _root_.ite_eq_left hab, map_add, derivative_C_mul, derivative_X, derivative_C, add_zero,
      mul_one, eval_C]
  have := sub_pos.mpr hab
  rw [cheb_apply, derivative_comp, eval_mul, h, eval_comp, abs_mul, abs_of_pos (by positivity)]
  gcongr
  simpa only [Function.iterate_one, derivative_T_eval_one, Int.cast_natCast] using
    abs_iterate_derivative_T_real_le n 1 (affine_bound hx)

/-- A Markov-type estimate on the derivative; polynomial dependence is sufficient. -/
lemma IsTest.derivative (hp : IsTest a b p) (hab : a < b) (x : ℝ) (hx : x ∈ Set.Icc a b) :
    |(derivative p).eval x| ≤ 4*((p.natDegree:ℝ)+1)^3/(b-a) := by
  conv_lhs => rw [← cheb_sum_repr a b (le_refl p.natDegree)]
  rw [map_sum, eval_finsetSum]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _
    (2 * (2/(b-a) * ((p.natDegree:ℝ)+1)^2)) ?_).trans (le_of_eq ?_))
  · intro j _
    rw [map_smul, eval_smul, smul_eq_mul, abs_mul]
    refine (mul_le_mul (cheb_repr_le hab hp _) (cheb_derivative hab _ _ hx)
      (abs_nonneg _) (by norm_num)).trans ?_
    have := sub_pos.mpr hab
    gcongr
    exact_mod_cast j.isLt.le
  · rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    ring

end

public section
section Series

variable {C' : Type*} [Category C'] [Preadditive C'] [Linear ℝ C'] {A B : C'}

/-- A series in Chebyshev moment coordinates. Use `(chebMoment a b).symm`
to synthesize a series with prescribed moments. -/
@[expose] def chebMoment (a b : ℝ) : Series A B ≃ₗ[ℝ] (ℕ → (A ⟶ B)) :=
  moment.trans ((cheb a b).constr ℝ).symm

lemma chebMoment_apply (a b : ℝ) (f : Series A B) (n : ℕ) :
    chebMoment a b f n = moment f (cheb a b n) :=
  Module.Basis.constr_symm_apply ..

lemma chebMoment_zero (a b : ℝ) (f : Series A B) :
    chebMoment a b f 0 = f 0 := by
  rw [chebMoment_apply, cheb_zero, moment_one_poly]

@[simp]
lemma moment_chebMoment_symm (a b : ℝ) (s : ℕ → (A ⟶ B)) (n : ℕ) :
    moment ((chebMoment a b).symm s) (cheb a b n) = s n := by
  rw [← chebMoment_apply, LinearEquiv.apply_symm_apply]

@[simp]
lemma chebMoment_symm_zero (a b : ℝ) (s : ℕ → (A ⟶ B)) :
    (chebMoment a b).symm s 0 = s 0 := by
  rw [← chebMoment_zero a b ((chebMoment a b).symm s), LinearEquiv.apply_symm_apply]

lemma moment_eq_sum_cheb (a b : ℝ) (f : Series A B) (hn : p.natDegree ≤ n) :
    moment f p = ∑ i : Fin (n+1), (cheb a b).repr p i • chebMoment a b f i := by
  conv_lhs => rw [← cheb_sum_repr a b hn]
  simp only [chebMoment_apply, map_sum, map_smul]

end Series

namespace PMWeight

variable {I : Type*} {C' : I → Type*} [∀ i, Category (C' i)] [∀ i, Preadditive (C' i)]
  [∀ i, Linear ℝ (C' i)] [∀ i, CostCat (C' i)] {A B : ∀ i, C' i}
  {u a b w : I → ℝ} {F : ∀ i, Series (A i) (B i)}

lemma to_cheb (hf : PMWeight u a b w F) :
    Weight (fun t : I × ℕ => |u t.1| + ell t.2) (fun t => w t.1)
      (fun t => chebMoment (a t.1) (b t.1) (F t.1) t.2) := by
  simp_rw [chebMoment_apply]
  exact ((hf.reindex Prod.fst).mono (by growth_bound)).test (fun _ => cheb_isTest _ _ _)
    (by simp only [cheb_natDegree]; growth_bound)

variable [∀ i, CostLinear ℝ (C' i)]

lemma of_cheb (hab : ∀ i, a i < b i)
    (hf : Weight (fun t : I × ℕ => |u t.1| + ell t.2) (fun t => w t.1)
      (fun t => chebMoment (a t.1) (b t.1) (F t.1) t.2)) :
    PMWeight u a b w F := by
  refine of_test fun J v r hu p hp hn => ?_
  refine ScaledWeight.congr ?_ (fun j =>
    (moment_eq_sum_cheb (a (r j)) (b (r j)) (F (r j)) (le_refl (p j).natDegree)).symm)
  refine ScaledWeight.sum ?_ (ScaledWeight.smul_moderate ?_ ?_)
  · simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    growth_bound
  · refine (hf.reindex (fun t : Σ j : J, Fin ((p j).natDegree+1) =>
      (r t.1, t.2.val))).mono ((hu.comp Sigma.fst).abs.add (Moderate.ell ?_))
    refine (hn.comp Sigma.fst).of_le' fun t => ?_
    rw [Nat.abs_cast, Nat.cast_le]
    exact Nat.le_of_lt_succ t.2.isLt
  · refine (Moderate.const _ 2).of_le' fun t => ?_
    rw [abs_norm, Real.norm_eq_abs]
    exact cheb_repr_le (hab _) (hp t.1) _

lemma iff_cheb (hab : ∀ i, a i < b i) :
    PMWeight u a b w F ↔
      Weight (fun t : I × ℕ => |u t.1| + ell t.2) (fun t => w t.1)
        (fun t => chebMoment (a t.1) (b t.1) (F t.1) t.2) :=
  ⟨to_cheb, of_cheb hab⟩

lemma synth (hab : ∀ i, a i < b i) {s : ∀ i, ℕ → (A i ⟶ B i)}
    (hs : Weight (fun t : I × ℕ => |u t.1| + ell t.2) (fun t => w t.1)
      (fun t => s t.1 t.2)) :
    PMWeight u a b w (fun i => (chebMoment (a i) (b i)).symm (s i)) := by
  simpa only [iff_cheb hab, LinearEquiv.apply_symm_apply] using hs

end PMWeight
end
end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
