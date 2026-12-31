module

public import OAI.Algebra.Langlands.Resultant.Equation.Axis
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Data.Finsupp.Order

/-!
# Macaulay matrix

A single determinant gives a sharp upper bound on the weight of a
primitive resultant: pivot in one equation as rarely as possible.
-/

noncomputable section
namespace OAI.Algebra.Langlands.Resultant.Equation

open MvPolynomial Classical

variable {ι : Type} [Fintype ι] {q D : ℕ}

private structure Pivot (ι : Type) (q D : ℕ) where
  i : Deg ι D → ι
  ok (e : Deg ι D) : q ≤ e.val (i e)

variable (p : Pivot ι q D)

private lemma choose_pivot (j : ι) (h : Fintype.card ι * q < D) :
    ∃ p : Pivot ι q D, ∀ e, p.i e = j → ∀ i ≠ j, e.val i < q := by
  have pick (e : Deg ι D) : ∃ i, q ≤ e.val i ∧ (i = j → ∀ u ≠ j, e.val u < q) := by
    by_cases he : ∃ i ≠ j, q ≤ e.val i
    · obtain ⟨i, hne, he⟩ := he
      exact ⟨i, he, fun w => (hne w).elim⟩
    push Not at he
    refine ⟨j, ?_, fun _ => he⟩
    by_contra! hn
    refine h.not_ge ?_
    calc
      D = ∑ i, e.val i := e.prop.symm.trans (Finsupp.degree_eq_sum _)
      _ ≤ ∑ _i : ι, q := Finset.sum_le_sum fun i _ => by
        obtain rfl | hi := eq_or_ne i j
        · exact hn.le
        · exact (he _ hi).le
      _ = _ := by simp
  choose i hi rest using pick
  exact ⟨⟨i, hi⟩, rest⟩

private lemma pivot_count (j : ι) (hp : ∀ e, p.i e = j → ∀ i ≠ j, e.val i < q) :
    Fintype.card {e // p.i e = j} ≤ q ^ Fintype.card {i // i ≠ j} := by
  let f : {e // p.i e = j} → ({i // i ≠ j} → Fin q) :=
    fun e i => ⟨e.val.val i.val, hp _ e.prop _ i.prop⟩
  suffices Function.Injective f by simpa using Fintype.card_le_of_injective f this
  rintro ⟨⟨e, he⟩, _⟩ ⟨⟨d, hd⟩, _⟩ eq
  have agree (i) (hi : i ≠ j) : e i = d i := congrArg Fin.val (congrFun eq ⟨i, hi⟩)
  have ha : ∑ i ∈ Finset.univ.erase j, e i = ∑ i ∈ Finset.univ.erase j, d i :=
    Finset.sum_congr rfl fun i hi => agree i (Finset.mem_erase.mp hi).1
  rw [Finsupp.degree_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at he hd
  have hj : e j = d j := by omega
  exact Subtype.ext (Subtype.ext (Finsupp.ext fun i => if h : i = j then h.symm ▸ hj else agree i h))

namespace Pivot

private def rest (e : Deg ι D) := e.val - Finsupp.single (p.i e) q

omit [Fintype ι] in
private lemma back (e : Deg ι D) :
    p.rest e + (eye q (p.i e)).val = e.val :=
  tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (p.ok e))

private def slot (e : Deg ι D) (u : Deg ι q) : Deg ι D :=
  ⟨p.rest e + u.val, by
    rw [map_add, u.prop.trans (eye q (p.i e)).prop.symm, ← map_add, back]
    exact e.prop⟩

variable {k : Type} [Field k]

private def mat : Matrix (Deg ι D) (Deg ι D) (MvPolynomial (Idx ι q) k) :=
  Matrix.of fun e d => ∑ u, if d = p.slot e u then X (p.i e, u) else 0

private lemma entry (a : Idx ι q → k) (e d : Deg ι D) :
    p.mat.map (eval a) e d = ∑ u, if d = p.slot e u then a (p.i e, u) else 0 := by
  simp [mat, apply_ite (eval _)]

private def val (x : ι → k) (z : ι →₀ ℕ) := ∏ i, (x i) ^ (z i)

private lemma bad_det (a : Idx ι q → k) (ha : Bad a) :
    eval a p.mat.det = 0 := by
  rw [RingHom.map_det]
  obtain ⟨x, hx, he⟩ := ha
  let v : Deg ι D → k := fun d => val x d.val
  have h : (p.mat.map (eval a)).mulVec v = 0 := by
    funext e
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, entry, Finset.sum_mul,
      ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    suffices ∑ u, a (p.i e, u) * v (p.slot e u) = run (row a (p.i e)) x * val x (p.rest e)
      by rw [this, he _, zero_mul]
    simp [run, form, eval_monomial, Finsupp.prod_fintype, row,
      Finset.sum_mul, v, slot, val, pow_add, Finset.prod_mul_distrib]
    exact Finset.sum_congr rfl fun _ _ => by rw [← mul_assoc, mul_right_comm]
  by_contra! hn
  have hz : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hn h
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  apply pow_ne_zero D hi
  simpa [v, val, eye, Finsupp.single_apply] using congrFun hz (eye D i)

private lemma bound [Infinite k] (r : Equation ι q k) (j : ι) :
    r.d ≤ Fintype.card {e // p.i e = j} := by
  let a : Idx ι q → k := fun u => if u.2 = eye q u.1 then 1 else 0
  refine bound_above r j a _ p.mat.det (p.bad_det) ?_
  intro t
  have h : p.mat.map (eval (dial j a t)) =
      Matrix.diagonal (fun e => if p.i e = j then t else 1) := by
    ext e d
    rw [entry, Finset.sum_eq_single (eye q (p.i e)), Matrix.diagonal_apply]
    · have h := show p.slot e (eye q (p.i e)) = e from Subtype.ext (p.back e)
      simp [dial, a, h, @eq_comm _ d e]
    · intro u _ hu
      simp [dial, a, hu]
    · simp
  rw [RingHom.map_det]
  change (p.mat.map _).det = _
  rw [h, Matrix.det_diagonal, ← Finset.prod_filter, Finset.prod_const,
    Fintype.card_subtype]

end Pivot

public lemma upper {k : Type} [Field k] [Infinite k] (r : Equation ι q k) (j : ι) :
    r.d ≤ q ^ Nat.card {i // i ≠ j} := by
  obtain ⟨p, hp⟩ := choose_pivot j (Nat.lt_succ_self (Fintype.card ι * q))
  rw [Nat.card_eq_fintype_card]
  exact (p.bound r j).trans (pivot_count p j hp)

end OAI.Algebra.Langlands.Resultant.Equation
