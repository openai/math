module

public import OAI.MathematicalPhysics.NewtonianGravity.FastCoord
public import OAI.MathematicalPhysics.NewtonianGravity.Three.TCore

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

public section

/-- Finite-dimensional variant of `cache_space`.

Use on an expression for a specific normed real vector space with
`NC.Coord`. Introduces high-priority scoped instances for fast paths
in search. Assumes the space is used with canonical structures
throughout (including on aliases). Profile since extra instances
do not always improve speed.
-/
scoped macro "cache_core " E:term : command => `(
  section
  set_option synthInstance.maxSize 512
  cache_space (priority := 1002) $E
  scoped instance (priority := 1002) : SMulCommClass ℝ ℝ $E := inferInstance
  scoped instance (priority := 1002) : NC.Coord $E := inferInstance
  scoped instance (priority := 1002) : FiniteDimensional ℝ $E := NC.Coord.finiteDimensional _
  scoped instance (priority := 1002) : CompleteSpace $E := inferInstance
  scoped instance (priority := 1002) : FastBox $E := {}
  end)

end
end OAI.MathematicalPhysics.NewtonianGravity.Three

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.FastCore

variable (D : Dim) (d : ℕ)

cache_core (Pairs d ℝ)
cache_core D.Weights
cache_core D.Field
cache_core D.Inputs
cache_core D.Base
cache_core D.Box
cache_core D.Args
cache_core D.State
cache_core D.ActPt

open Two Final

variable (d : ℕ)

-- Our own cache scope for PC, since we also want FastBox and Coord on it.
cache_core (PC d)
cache_core (Loc d)
cache_core (PC d × ℝ × ℝ)

end OAI.MathematicalPhysics.NewtonianGravity.Three.FastCore
