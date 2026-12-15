module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! Polynomials with integral coefficients. -/

public section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open MvPolynomial

def intPoly (ν A : Type) [Field A] : Subring (MvPolynomial ν A) :=
  (map (integralClosure ℤ A).toSubring.subtype).range

variable {ν A : Type} [Field A]

theorem intPoly_coeff {f : MvPolynomial ν A} (hf : f ∈ intPoly ν A) (d : ν →₀ ℕ) :
    IsIntegral ℤ (f.coeff d) := by
  obtain ⟨g, rfl⟩ := hf
  rw [coeff_map]
  exact (g.coeff d).2

theorem intPoly_C {x : A} (hx : IsIntegral ℤ x) :
    C x ∈ intPoly ν A :=
  ⟨C ⟨x,hx⟩, map_C _ _⟩

theorem intPoly_X (j : ν) : X j ∈ intPoly ν A :=
  ⟨X j, map_X _ _⟩

end OAI.NumberTheory.Beal.Gauss
