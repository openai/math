module

public import OAI.MathematicalPhysics.NewtonianGravity.Center
public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisDefs
public import Mathlib.Analysis.Quaternion

/-!
# Numerical coordinates for angular variables

For `Center`, uses the defining product coordinates in every dimension;
at d=2 and d=3 is definitionally the ordinary pair/product `Coord`
instance. Use with a variable `d` or a numerical literal for the dimension
(Lean instance search needn’t infer here at expressions like `d+2`).
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity

open NC
open scoped Quaternion

instance NC.instCoordQuaternion : Coord ℍ :=
  .ofEquiv Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv

instance Center.instCoord (d : ℕ) : Coord (Center d) := by
  match d with
  | 0 | 1 => exact (inferInstance : Coord (V 0 × V 0))
  | 2 => exact (inferInstance : Coord Pair)
  | 3 => exact (inferInstance : Coord (Pair × Pair))
  | _ + 4 => exact inferInstance

end OAI.MathematicalPhysics.NewtonianGravity
