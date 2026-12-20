module

public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Charpoly.BaseChange


@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Spectral

open Polynomial

variable {K V : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [Module.Finite K V]

section
variable [IsAlgClosed K]

private theorem induction_split {P : K[X] → Prop}
    (c : ∀ a, P (C a)) (root : ∀ a, P (C a - X))
    (mul : ∀ p q, P p → P q → P (p*q)) (p : K[X]) : P p := by
  rw [(IsAlgClosed.splits p).eq_prod_roots]
  refine mul _ _ (c _) ?_
  generalize p.roots = s
  induction s using Multiset.induction_on with
  | empty => simpa using c 1
  | cons a _ ih =>
    rw [Multiset.map_cons, Multiset.prod_cons,
      show X - C a = C (-1) * (C a - X) by simp]
    exact mul _ _ (mul _ _ (c _) (root _)) ih

theorem det_aeval (f : Module.End K V) (p : K[X]) :
    (aeval f p).det = (f.charpoly.roots.map fun z => p.eval z).prod := by
  revert p
  refine induction_split ?_ ?_ ?_
  · intro a
    rw [aeval_C, Algebra.algebraMap_eq_smul_one, LinearMap.det_smul]
    simp [← (IsAlgClosed.splits _).natDegree_eq_card_roots, LinearMap.charpoly_natDegree]
  · intro a
    rw [map_sub, aeval_C, aeval_X, ← LinearMap.eval_charpoly]
    simpa [eval_multiset_prod] using congrArg (eval a)
      ((IsAlgClosed.splits _).eq_prod_roots_of_monic f.charpoly_monic)
  · intro r s hr hs
    rw [map_mul, map_mul, hr, hs, ← Multiset.prod_map_mul]
    simp

theorem roots_aeval (f : Module.End K V) (p : K[X]) :
    (aeval f p).charpoly.roots = f.charpoly.roots.map (fun z => p.eval z) := by
  rw [← roots_multiset_prod_X_sub_C (f.charpoly.roots.map _)]
  refine congrArg roots (Polynomial.funext fun a => ?_)
  rw [LinearMap.eval_charpoly]
  simpa [eval_multiset_prod] using det_aeval f (C a - p)


lemma roots_pow (f : Module.End K V) (n : ℕ) :
    (f ^ n).charpoly.roots = f.charpoly.roots.map (· ^ n) := by
  simpa using roots_aeval f (X ^ n)

end

lemma roots_map_pow {L : Type*} [Field L] [IsAlgClosed L]
    (f : Module.End K V) (i : K →+* L) (n : ℕ) :
    ((f ^ n).charpoly.map i).roots = (f.charpoly.map i).roots.map (· ^ n) := by
  let := i.toAlgebra
  change ((f ^ n).charpoly.map (algebraMap K L)).roots =
    (f.charpoly.map (algebraMap K L)).roots.map _
  rw [← LinearMap.charpoly_baseChange, ← LinearMap.charpoly_baseChange,
    LinearMap.baseChange_pow, roots_pow]

lemma trace_eq (f : Module.End K V) :
    LinearMap.trace K V f = -f.charpoly.nextCoeff := by
  classical
  rw [LinearMap.trace_eq_matrix_trace K (Module.Free.chooseBasis K V),
    Matrix.trace_eq_neg_charpoly_nextCoeff]
  rfl

lemma map_reverse {L : Type*} [Field L] (p : K[X]) (i : K →+* L) :
    p.reverse.map i = (p.map i).reverse := by
  simp only [reverse, reflect_map, natDegree_map]

lemma eval_reverse_mul (p : K[X]) (t : K) (ht : t ≠ 0) :
    p.reverse.eval t * t⁻¹ ^ p.natDegree = p.eval t⁻¹ := by
  let := invertibleOfNonzero (inv_ne_zero ht)
  simpa using eval₂_reverse_mul_pow (RingHom.id K) t⁻¹ p

lemma eval_one_reverse (p : K[X]) : p.reverse.eval 1 = p.eval 1 := by
  simpa using eval_reverse_mul p 1 one_ne_zero

lemma eval_reverse_charpoly (f : Module.End K V) (t : K) :
    f.charpoly.reverse.eval t = (1 - t • f).det := by
  by_cases ht : t = 0
  · rw [ht, ← coeff_zero_eq_eval_zero, coeff_zero_reverse, f.charpoly_monic, zero_smul,
        sub_zero, map_one]
  · apply mul_right_cancel₀ (pow_ne_zero f.charpoly.natDegree (inv_ne_zero ht))
    rw [eval_reverse_mul _ _ ht, LinearMap.eval_charpoly, LinearMap.charpoly_natDegree,
      mul_comm, ← LinearMap.det_smul, smul_sub, inv_smul_smul₀ ht,
      Algebra.algebraMap_eq_smul_one]

lemma charpoly_inverse [Infinite K] (f g : Module.End K V) (e : f * g = 1) :
    C ((f.charpoly.eval 0)⁻¹) * f.charpoly.reverse = g.charpoly := by
  have ne : LinearMap.det (-f) ≠ 0 := by
    apply left_ne_zero_of_mul (b := LinearMap.det (-g))
    rw [← map_mul, neg_mul_neg, e, map_one]
    exact one_ne_zero
  apply Polynomial.funext
  intro t
  rw [eval_mul, eval_C, LinearMap.eval_charpoly, map_zero, zero_sub,
    eval_reverse_charpoly, LinearMap.eval_charpoly]
  apply mul_left_cancel₀ ne
  rw [mul_inv_cancel_left₀ ne, ← map_mul]
  congr 1
  rw [neg_mul, mul_sub, e, ← Algebra.commutes, ← Algebra.smul_def, neg_sub]

lemma reverse_prod_roots [IsAlgClosed K] {p : K[X]} (h : p.Monic) :
    p.reverse = (p.roots.map (fun α => 1 - C α * X)).prod := by
  conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic h]
  induction p.roots using Multiset.induction_on with
  | empty => simp [reverse, reflect_one]
  | @cons α s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, ih,
        Multiset.map_cons, Multiset.prod_cons,
        reverse, natDegree_X_sub_C, reflect_sub, reflect_one_X, reflect_C, pow_one]

end OAI.AlgebraicGeometry.FunctionFieldBSD.FFPoly.Spectral
