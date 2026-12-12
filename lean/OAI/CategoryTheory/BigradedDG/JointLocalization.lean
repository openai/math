import OAI.CategoryTheory.BigradedDG.BarLocalization
import OAI.CategoryTheory.BigradedDG.Morita.Kunneth

/-!
The bar model gives a simultaneous localization with a strict localization map.
-/

namespace OAI.CategoryTheory.BigradedDG

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

namespace JointLocalization

variable {J : Morita.DGAlgebra} {I : Type} [Fintype I] (x : Morita.JetEvaluation J)
  (h : Morita.CommutativeAntidiagonal J)

def polynomialMap :
    Morita.PolynomialRing I →ₐ[ℂ] Morita.AlgebraCohomology (Morita.tensorPower J I) :=
  Morita.CentralFractions.eval (fun i => (Morita.includePowerFactor J i).ring x.constantTerm)
    (fun _ _ => (h.tensorPower I).comm ..)

lemma polynomialMap_X (i : I) :
    polynomialMap x h (MvPolynomial.X i) = (Morita.includePowerFactor J i).ring x.constantTerm :=
  Morita.CentralFractions.eval_X _ _ _

variable (D : Set (Morita.PolynomialRing I))

lemma ore : Morita.OreSystem (Morita.generatedFamilies (polynomialMap x h '' D)) := by
  refine Morita.CentralFractions.centralAntidiagonal_ore ?_
  rintro _ ⟨p, -, rfl⟩
  exact (h.tensorPower I).centralAntidiagonal
    (Morita.CentralFractions.polynomial_degree (polynomialMap x h)
      (fun i => by rw [polynomialMap_X]; exact (Morita.includePowerFactor J i).mapCohomology.map_degree x.constantTerm_degree) p)

def strictLocalization :
    BarLocalization.StrictLocalization (Morita.generatedFamilies (polynomialMap x h '' D)) :=
  BarLocalization.localization (ore x h D)

def localizedTensorPower : Morita.JetLocalization x D where
  eval := polynomialMap x h
  at_var := polynomialMap_X x h
  localization := (strictLocalization x h D).toLocalization
  commutativeAntidiagonal := (h.tensorPower I).localize (strictLocalization x h D).loc

end JointLocalization

def jointLocalization : Morita.JetLocalizations := ⟨JointLocalization.localizedTensorPower⟩

end

end OAI.CategoryTheory.BigradedDG
