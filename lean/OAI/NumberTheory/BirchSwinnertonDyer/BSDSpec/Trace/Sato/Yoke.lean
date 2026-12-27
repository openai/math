module
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The joint variant: tensor with a finite permutation representation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
open Matrix

variable {R : Type} [CommSemiring R] {G : Type} [Group G]
  {m n D : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [Group D] [Fintype D] [DecidableEq D]

/-- Kronecker product (tensor two representations). -/
def kron (V : G →* GL m R) (W : G →* GL n R) : G →* GL (m × n) R where
  toFun g := GeneralLinearGroup.kronecker (V g) (W g)
  map_one' := by rw [map_one, map_one]; exact Units.ext one_kronecker_one
  map_mul' g h := by rw [map_mul, map_mul]; exact Units.ext (mul_kronecker_mul ..)

/-- Permutation matrices for the left regular action through `π`. -/
def yaws (R : Type) [CommSemiring R] (π : G →* D) : G →* GL D R :=
  permMatrixHom.toHomUnits.comp ((MulAction.toPermHom D D).comp π)

/-- Tensor with the regular representation through `π`. -/
def yoke (V : G →* GL n R) (π : G →* D) : G →* GL (n × D) R :=
  kron V (yaws R π)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato
