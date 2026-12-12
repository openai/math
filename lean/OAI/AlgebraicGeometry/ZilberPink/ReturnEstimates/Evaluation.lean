module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.PolynomialInduction
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# External evaluation properties

Internal polynomial of standard degree, in standard arity.
If an external derivation kills all coefficients, we can compute
the derivative of a value using internal partial derivatives and a
tangent vector. Also evaluation membership and automorphism transport.

See in particular OAI.NumberTheory.Transcendence.LocalEstimates.Ink.Line for the native angle
on this (and `df` there for fderiv = pderiv-sum).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard OAI.NumberTheory.Transcendence.Groups

section
open MvPolynomial

section
variable [M : World]

abbrev Space (i : ★ FI) := ★(i → ℂ)
abbrev atIdx {i : ★ FI} (x : Space i) (j : ★ i.α) : ★ ℂ := ☆(x j)

abbrev MP.der {i : ★ FI} (p : MP i) (x v : Space i) : ★ ℂ :=
  ☆(∑ j, MvPolynomial.eval x (pderiv j p) * v j)

end

/-- Charge via `have := ‡evalWorld`. -/
class EvalWorld (M : World) [Arith M] : Prop where
  eval_zero {i : ★ FI} (x : Space i) : (MP.zero i).eval x = 0
  eval_C {i : ★ FI} (x : Space i) (a : ★ ℂ) : (MP.C i a).eval x = a
  eval_X {i : ★ FI} (x : Space i) (j : ★ i.α) :
    (MP.X j).eval x = atIdx x j
  eval_add {i : ★ FI} (x : Space i) (p q : MP i) :
    (p.add q).eval x = p.eval x + q.eval x
  eval_mul {i : ★ FI} (x : Space i) (p q : MP i) :
    (p.mul q).eval x = p.eval x * q.eval x
  der_zero {i : ★ FI} (x v : Space i) :
    (MP.zero i).der x v = 0
  der_C {i : ★ FI} (x v : Space i) (a : ★ ℂ) :
    (MP.C i a).der x v = 0
  der_X {i : ★ FI} (x v : Space i) (j : ★ i.α) :
    (MP.X j).der x v = atIdx v j
  der_add {i : ★ FI} (x v : Space i) (p q : MP i) :
    (p.add q).der x v = p.der x v + q.der x v
  der_mul {i : ★ FI} (x v : Space i) (p q : MP i) :
    (p.mul q).der x v = p.eval x * q.der x v + q.eval x * p.der x v

theorem evalWorld : ∀ᵂ M, EvalWorld M := by
  eventually M =>
  constructor <;> transfer <;> intros
  · exact map_zero _
  · exact eval_C ..
  · exact eval_X ..
  · exact map_add ..
  · exact map_mul ..
  · simp
  · simp
  · simp [pderiv_X, Pi.single_apply, apply_ite]
  · simp [add_mul, Finset.sum_add_distrib]
  · simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
      Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]

end

open EvalWorld

theorem mv_eval_closed :
    ∀ᵂ M, ∀ {i : ★ FI}, Standard ☆(Fintype.card i) →
      ∀ (Q : ★ ℂ → Prop), Q 0 → (∀ x y, Q x → Q y → Q (x+y)) →
      (∀ x y, Q x → Q y → Q (x*y)) →
      ∀ {x : Space i}, (∀ j, Q (atIdx x j)) →
        ∀ {p : MP i}, LimitedDegree p → Coeffs Q p → Q (p.eval x) := by
  eventually M =>
  have := ‡evalWorld
  intro i hi Q hz ha hm x hx p hp hq
  refine ‡mv_induction hi Q (fun p ↦ Q (p.eval x)) ?_ ?_ ?_ ?_ p hp hq
  · rwa [eval_zero]
  · intro x hx; rwa [eval_C]
  · intro p j hp; rw [eval_mul, eval_X]; exact hm _ _ hp (hx j)
  · intro p q hp hq; rw [eval_add]; exact ha _ _ hp hq

theorem mv_eval_mem :
    ∀ᵂ M, ∀ {i : ★ FI}, Standard ☆(Fintype.card i) →
      ∀ (K : Subfield (★ ℂ)) {x : Space i}, (∀ j, atIdx x j ∈ K) →
        ∀ {p : MP i}, LimitedDegree p → Coeffs (· ∈ K) p → p.eval x ∈ K := by
  eventually M =>
  intro i hi K x hx p hp hq
  exact ‡mv_eval_closed hi (· ∈ K) K.zero_mem (fun _ _ ↦ K.add_mem)
    (fun _ _ ↦ K.mul_mem) hx hp hq

theorem mv_map_eval :
    ∀ᵂ M, ∀ {i : ★ FI}, Standard ☆(Fintype.card i) →
      ∀ (f : ★ ℂ →+* ★ ℂ) {x y : Space i},
      (∀ j, f (atIdx x j) = atIdx y j) →
      ∀ {p : MP i}, LimitedDegree p → Coeffs (fun z ↦ f z = z) p →
        f (p.eval x) = p.eval y := by
  eventually M =>
  have := ‡evalWorld
  intro i hi f x y hx p hp hq
  refine ‡mv_induction hi _ (fun p ↦ f (p.eval x) = p.eval y) ?_ ?_ ?_ ?_ p hp hq
  · rw [eval_zero, eval_zero, map_zero]
  · intro a ha; rwa [eval_C, eval_C]
  · intro p j h; rw [eval_mul, eval_mul, eval_X, eval_X, map_mul, h, hx]
  · intro p q h k; rw [eval_add, eval_add, map_add, h, k]

theorem mv_deriv_eval :
    ∀ᵂ M, ∀ {i : ★ FI}, Standard ☆(Fintype.card i) →
      ∀ (D : Derivation ℚ (★ ℂ) (★ ℂ)) {x v : Space i},
      (∀ j, D (atIdx x j) = atIdx v j) →
      ∀ {p : MP i}, LimitedDegree p → Coeffs (fun z ↦ D z = 0) p →
        D (p.eval x) = p.der x v := by
  eventually M =>
  have := ‡evalWorld
  intro i hi D x v hx p hp hq
  refine ‡mv_induction hi _ (fun p ↦ D (p.eval x) = p.der x v) ?_ ?_ ?_ ?_ p hp hq
  · rw [eval_zero, map_zero, der_zero]
  · intro a ha; rwa [eval_C, der_C]
  · intro p j h
    rw [eval_mul, D.leibniz, h, der_mul, der_X, eval_X, hx,
      smul_eq_mul, smul_eq_mul]
  · intro p q h k; rw [eval_add, der_add, map_add, h, k]

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
