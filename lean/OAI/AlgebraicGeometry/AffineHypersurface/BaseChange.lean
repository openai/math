module

public import OAI.AlgebraicGeometry.AffineHypersurface.Points
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# Base change of a basic open on a hypersurface

Both the equation and the polynomial defining the open are transported along
the base change. The equivalence sends each coordinate to the same coordinate
over the new base.
-/

namespace OAI.AlgebraicGeometry.AffineHypersurface

public noncomputable section

open _root_.MvPolynomial TensorProduct

variable {ι R : Type*} [CommRing R] (q g : MvPolynomial ι R)
  (S : Type*) [CommRing S] [Algebra R S]

local notation "φ" => MvPolynomial.map (algebraMap R S)

/-- The canonical homomorphism on rings of functions. -/
def baseChangeMap : BasicOpenRing q g →ₐ[R] BasicOpenRing (φ q) (φ g) :=
  specialize q g (x := coordinates (φ q) (φ g)) (by
    rw [← aeval_map_algebraMap S _ q, aeval_coordinates, restrict_self]) (by
    rw [← aeval_map_algebraMap S _ g, aeval_coordinates]
    exact isUnit_restrict ..)

@[simp]
theorem baseChangeMap_coordinates (i : ι) :
    baseChangeMap q g S (coordinates q g i) = coordinates (φ q) (φ g) i :=
  congrFun (specialize_coordinates ..) i

private def toTensor : BasicOpenRing (φ q) (φ g) →ₐ[S] S ⊗[R] BasicOpenRing q g :=
  let j : BasicOpenRing q g →ₐ[R] S ⊗[R] BasicOpenRing q g :=
    _root_.Algebra.TensorProduct.includeRight
  specialize (φ q) (φ g) (x := j ∘ coordinates q g) (by
    rw [aeval_map_algebraMap, ← hom_restrict, restrict_self, map_zero]) (by
    rw [aeval_map_algebraMap, ← hom_restrict]
    exact (isUnit_restrict q g).map j)

private theorem toTensor_coordinates (i : ι) :
    toTensor q g S (coordinates (φ q) (φ g) i) = 1 ⊗ₜ[R] coordinates q g i := by
  simp [toTensor, coordinates]

def baseChangeEquiv : (S ⊗[R] BasicOpenRing q g) ≃ₐ[S] BasicOpenRing (φ q) (φ g) :=
  AlgEquiv.ofAlgHom (AlgHom.liftEquiv R S _ _ (baseChangeMap q g S))
    (toTensor q g S) (by
      apply hom_ext
      funext i
      simp [toTensor_coordinates]) (by
      apply _root_.Algebra.TensorProduct.ext_ring
      apply hom_ext
      funext i
      simp [toTensor_coordinates])

@[simp]
theorem baseChangeEquiv_tmul (s : S) (f : BasicOpenRing q g) :
    baseChangeEquiv q g S (s ⊗ₜ[R] f) = s • baseChangeMap q g S f := by
  simp [baseChangeEquiv]

@[simp]
theorem baseChangeEquiv_symm_coordinates (i : ι) :
    (baseChangeEquiv q g S).symm (coordinates (φ q) (φ g) i) = 1 ⊗ₜ[R] coordinates q g i :=
  toTensor_coordinates q g S i

end

end OAI.AlgebraicGeometry.AffineHypersurface
