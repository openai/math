module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-!
# Differentiating through an algebraic dependence

Code: `critical` adapts `OAI.NumberTheory.PadicHodge.Positive.Improvement.critical`;
`chain` adapts `PadicSchanuel.PolynomialContact.TangentDimension` chain.
Copied/adapted both exists_legendre snippets pderiv_const and totalDegree_pderiv_lt
from respectively PeriodRelations.LevelFour.PositiveImprovement, PeriodRelations.LevelFour.PositiveRational
(reduce import surface).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi.Mahler

open MvPolynomial

variable {K A I : Type} [Field K] [CharZero K] [CommRing A] [Algebra K A]

private lemma pderiv_const {I L : Type} [Field L] [CharZero L] (p : MvPolynomial I L)
    (h : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  classical
  ext d
  rw [coeff_C]
  split
  · subst d; rfl
  next hd =>
    obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra! e
      exact hd (Finsupp.ext fun i => (e i).symm)
    have le := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    have hc := coeff_pderiv (i := i) p (d - Finsupp.single i 1)
    rw [h, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, tsub_add_cancel_of_le le] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_right (by norm_cast)

omit [CharZero K] in
private lemma totalDegree_pderiv_lt {I : Type} {p : MvPolynomial I K} {i : I} (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  obtain ⟨m,hm,e⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr h)
    (fun m => m.sum fun _ n => n)
  rw [totalDegree, e]
  rw [mem_support_iff, coeff_pderiv] at hm
  have := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hm))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at this
  simpa using this

private lemma critical [Nontrivial A] (x : I → A) (h : ¬ AlgebraicIndependent K x) :
    ∃ p : MvPolynomial I K, aeval x p = 0 ∧ ∃ j, aeval x (pderiv j p) ≠ 0 := by
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨p,⟨hv,hp⟩,hm⟩ := (measure totalDegree).wf.has_min
    {p : MvPolynomial I K | aeval x p = 0 ∧ p ≠ 0} h
  obtain ⟨j,hj⟩ : ∃ j, pderiv j p ≠ 0 := by
    by_contra! h
    rw [pderiv_const p h] at hp hv
    rw [aeval_C, map_eq_zero] at hv
    exact hp (by rw [hv, map_zero])
  exact ⟨p,hv,j, fun e => hm _ ⟨e,hj⟩ (totalDegree_pderiv_lt hj)⟩

omit [CharZero K] in
private lemma chain (D : Derivation K A A) (x : Fin 2 → A) (P : MvPolynomial (Fin 2) K) :
    ∑ j, aeval x (pderiv j P) * D (x j) = D (aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C => simp
  | add _ _ hp hq => simp only [map_add, add_mul, Finset.sum_add_distrib, hp, hq]
  | mul_X _ _ hp =>
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, apply_ite, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hp]

lemma pair [IsDomain A] (a b : A) (h : ¬ AlgebraicIndependent K ![a,b])
    (D : Derivation K A A) (hb : D b ≠ 0) :
    (∃ p : MvPolynomial (Fin 2) K, aeval ![a,b] p = 0 ∧ aeval ![a,b] (pderiv 0 p) ≠ 0) ∧
      ∀ δ : Derivation K A A, δ a * D b = D a * δ b := by
  obtain ⟨p,hp,j,hj⟩ := critical _ h
  let X i := aeval ![a,b] (pderiv i p)
  have t (δ : Derivation K A A) : X 0 * δ a + X 1 * δ b = 0 := by
    simpa [X, Fin.sum_univ_two,hp] using chain δ ![a,b] p
  have h0 : X 0 ≠ 0 := by
    intro e
    have h1 : X 1 = 0 := by simpa [e,hb] using t D
    have : ∀ i, X i = 0 := Fin.forall_fin_two.mpr ⟨e,h1⟩
    exact hj (this j)
  refine ⟨⟨p,hp,h0⟩, fun δ => mul_left_cancel₀ h0 ?_⟩
  linear_combination D b * t δ - δ b * t D

end OAI.AlgebraicGeometry.ZilberPink.Jacobi.Mahler
