module

public import OAI.Algebra.Langlands.Resultant.Character
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Weight of a resultant along an axis
-/

@[expose] public section
noncomputable section

namespace OAI.Algebra.Langlands.Resultant.Equation

open Polynomial
variable {ι k : Type} [Fintype ι] {q : ℕ} [Field k] [Infinite k]
variable (r : Equation ι q k) (j : ι) (a : Idx ι q → k)
open Classical

/-- Rescale just row j of an input. -/
def dial (t : k) : Idx ι q → k := fun i => (if i.1 = j then t else 1) * a i

omit [Infinite k] in
lemma dial_eval (t : k) : MvPolynomial.eval (dial j a t) r.poly =
    t ^ r.d * MvPolynomial.eval a r.poly := by
  unfold dial
  simpa using r.weight a (fun i => if i = j then t else 1)

omit [Fintype ι] [Infinite k] in
private lemma along (g : MvPolynomial (Idx ι q) k) :
    ∃ h : k[X], ∀ t, h.eval t = MvPolynomial.eval (dial j a t) g := by
  refine ⟨MvPolynomial.aeval (fun i => (if i.1 = j then X else 1) * C (a i)) g,
    fun t => ?_⟩
  change aeval t _ = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, MvPolynomial.aeval_eq_eval]
  congr
  ext i
  by_cases e : i.1 = j <;> simp [dial, e]
  exact mul_comm ..

lemma bound_above (n : ℕ) (g : MvPolynomial (Idx ι q) k)
    (h : ∀ b, Bad b → MvPolynomial.eval b g = 0)
    (hg : ∀ t, MvPolynomial.eval (dial j a t) g = t ^ n) : r.d ≤ n := by
  obtain ⟨s, rfl⟩ := r.dvd g h
  obtain ⟨f, hf⟩ := along j a s
  have e : X ^ r.d ∣ (X ^ n : k[X]) := by
    refine ⟨C (MvPolynomial.eval a r.poly) * f, Polynomial.funext fun t => ?_⟩
    rw [eval_pow, eval_X, ← hg, map_mul, r.dial_eval, eval_mul, eval_mul,
      eval_pow, eval_X, eval_C, hf, mul_assoc]
  by_contra! hn
  simpa using X_pow_dvd_iff.mp e n hn

lemma bound_below (ha : ¬ Bad a) (n : ℕ) (g : k[X])
    (hg : ∀ t, g.eval t = MvPolynomial.eval (dial j a t) r.poly)
    (h : X ^ n ∣ g) : n ≤ r.d := by
  have e : g = X ^ r.d * C (MvPolynomial.eval a r.poly) :=
    Polynomial.funext fun t => by rw [hg, dial_eval, eval_mul, eval_pow, eval_X, eval_C]
  by_contra! hn
  apply ha
  rw [← r.root]
  simpa [e] using X_pow_dvd_iff.mp h _ hn

end OAI.Algebra.Langlands.Resultant.Equation
