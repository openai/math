module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The plane condition

Symbol hypotheses for the pocket-minor proof (F §D5, compact
transmission).

The principal system on diagonal jets lives at plane order.
Homogeneity helps give polynomial criteria for inversion;
crucially only **one reference configuration** needs a rank check.
There, we ask for surjectivity of the symbol at **every**
nonzero complex covector (including axial component).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open MvPolynomial

/-- The plane condition.

* `ref`: specialization of parameters.
* `s`: symbol variables, indexed by `Option d` in use —
  base active derivatives (`some i`) and axial frequency (`none`).
* `A`: plane operator, as polynomial matrix. -/
structure Plane {s Row Col R : Type} [Fintype Col] [CommRing R] [Algebra ℂ R]
    (ref : R →ₐ[ℂ] ℂ) (A : Matrix Row Col (MvPolynomial s R)) : Prop where
  graded : ∃ (r : Row → ℕ) (c : Col → ℕ), ∀ i j (k : s),
    (A i j * X k ^ c j).IsHomogeneous (r i)
  rank (ξ : s → ℂ) : ξ ≠ 0 →
    Function.Surjective (A.map (eval₂Hom ref.toRingHom ξ)).mulVec

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Minor
