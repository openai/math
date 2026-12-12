module

public import Mathlib.LinearAlgebra.Lagrange

/-!
# Interpolation with one common index

The algebraic part of the catalyst interpolation step in Chapter 11
of the ERH manuscript. The site receiving the values `zᵢ+c wᵢ` and
the shared index `c` emits (after summing over `c`) the tuple of labels
encoding `wᵢ`, via a local linear map with the matrix entries below.

Equivalently to interpolating the top coefficient, we extrapolate at
0 from the nodes `c⁻¹` (after combining the two Vandermonde maps).
-/

open Finset Polynomial

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

/-- Recover any tuple of labels encoded injectively in the field via `f`.
Sufficiently many nonzero choices for the *shared* scalar suffice,
uniformly in all translates `z`.

The local matrix using this kernel has input basis labels for `c` and the
tuple of values `zᵢ+c f(aᵢ)` (ranging over a suitable finite set in applications).
It has output basis labels `b`.
-/
public theorem exists_decoder {F I A D : Type*} [Field F] [Finite I] [Finite A]
    [Fintype D] [DecidableEq (I → A)] {f : A → F} (hf : Function.Injective f)
    {s : D → F} (hs : Function.Injective s) (hs0 : ∀ d, s d ≠ 0)
    (hcard : Nat.card I * Nat.card A < Fintype.card D) :
    ∃ K : D → (I → F) → (I → A) → F, ∀ (a : I → A) (z : I → F) (b : I → A),
      (∑ d, K d (fun i => z i + s d * f (a i)) b) = if a = b then 1 else 0 := by
  classical
  cases nonempty_fintype I
  cases nonempty_fintype A
  let L := Lagrange.basis univ f
  let t (d : D) := (s d)⁻¹
  let weight (d : D) := (Lagrange.basis univ t d).eval 0
  refine ⟨fun d y b => (∏ i, (L (b i)).eval (t d * y i)) * weight d, ?_⟩
  intro a z b
  let p := ∏ i, (L (b i)).comp (X * C (z i) + C (f (a i)))
  have hp : p.natDegree ≤ Fintype.card I * Fintype.card A := by
    dsimp [p]
    refine (natDegree_prod_le _ _).trans ?_
    convert Finset.sum_le_sum (g := fun _ => Fintype.card A) ?_ using 1
    · simp
    intro i _
    refine natDegree_comp_le.trans ?_
    conv_rhs => rw [← mul_one (Fintype.card A)]
    apply Nat.mul_le_mul
    · unfold L
      rw [Lagrange.natDegree_basis hf.injOn (mem_univ _)]
      exact Nat.sub_le _ _
    · compute_degree!
  have hd : p.degree < (#(univ : Finset D) : WithBot ℕ) := by
    refine degree_le_natDegree.trans_lt ?_
    exact_mod_cast hp.trans_lt (by simpa [Nat.card_eq_fintype_card] using hcard)
  calc
    _ = ∑ d, p.eval (t d) * weight d := by
      simp only [p, eval_prod, eval_comp, eval_add, eval_mul, eval_X, eval_C, mul_add, t,
        inv_mul_cancel_left₀ (hs0 _)]
    _ = p.eval 0 := by
      have ht : Function.Injective t := inv_injective.comp hs
      conv_rhs => rw [Lagrange.eq_interpolate ht.injOn hd]
      rw [Lagrange.interpolate_apply, eval_finsetSum]
      simp [weight]
    _ = _ := by
      have h (x y : A) : (L y).eval (f x) = if x = y then 1 else 0 := by
        split_ifs with h
        · subst y
          exact Lagrange.eval_basis_self hf.injOn (mem_univ _)
        · exact Lagrange.eval_basis_of_ne (Ne.symm h) (mem_univ _)
      simp [p, eval_prod, eval_comp, h, prod_ite_zero, ← funext_iff]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
