module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv

/-! Evaluation and pullback of covariant 4-tensors (e.g., Riemann curvature). -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology
set_option autoImplicit false

variable {d e : ℕ}

def Arr4.eval (R : Arr4 d) (u v w z : X d) : ℝ :=
  ∑ i, ∑ j, u i * v j * (R i j).bil w z

def Mat.col (A : Mat d e) (j : Fin e) : X d := fun i => A i j

def Arr4.pull (R : Arr4 d) (A : Mat d e) : Arr4 e :=
  fun i j k l => R.eval (A.col i) (A.col j) (A.col k) (A.col l)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
