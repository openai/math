module

public import OAI.AlgebraicGeometry.ZilberPink.Period.System

/-!
# Complexifying polynomials
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

variable {E : IntermediateField ℚ ℂ} {i : Type}

@[expose] def complexify : MvPolynomial i E →+* MvPolynomial i ℂ :=
  MvPolynomial.map (algebraMap E ℂ)

lemma coeff_complexify (p : MvPolynomial i E) (d) :
    (complexify p).coeff d = p.coeff d := MvPolynomial.coeff_map _ _ _

lemma range_complexify (p : MvPolynomial i ℂ) (h : ∀ d, p.coeff d ∈ E) :
    ∃ q : MvPolynomial i E, complexify q = p := by
  apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
  intro x hx
  obtain ⟨d,_,rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hx
  exact ⟨⟨_,h d⟩,rfl⟩

variable {H : Hall} {R : Type} [CommRing R] [Algebra ℂ R]

lemma sol_aeval (x : i → H.A) (p : MvPolynomial i H.E)
    (z : Sol ((algebraMap ℂ R).comp (algebraMap H.E ℂ)) H.A) :
    z (MvPolynomial.aeval x p) = MvPolynomial.aeval (z ∘ x) (complexify p) := by
  induction p using MvPolynomial.induction_on with
  | C => simp [complexify]
  | add _ _ a b => simp [a,b]
  | mul_X _ _ a => simp [a,complexify]

lemma eval_aeval (x : i → H.A) (p : MvPolynomial i H.E)
    (s : H.Mark) :
    H.eval s (MvPolynomial.aeval x p) =
      MvPolynomial.eval (H.eval s ∘ x) (complexify p) := by
  rw [← MvPolynomial.aeval_eq_eval]
  exact sol_aeval x p (H.loc s)

lemma surj_aeval {x : i → H.A} (h : Algebra.adjoin H.E (Set.range x) = ⊤) :
    Function.Surjective (MvPolynomial.aeval (R := H.E) x) := by
  rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range]
  exact h

end OAI.AlgebraicGeometry.ZilberPink.Period
