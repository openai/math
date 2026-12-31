module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv
public import Mathlib.Analysis.Real.Sqrt

/-! # Connection pullback and coordinate density -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {d : ℕ}

/-- Pullback of a connection by a local diffeomorphism; given the
connection coefficients at the image point. -/
def pullChrist (F : X d → X d) (x : X d) (Γ : Arr3 d) : Arr3 d :=
  fun k i j => ∑ a, (jac F x).inv k a *
    (pd i (pd j F) x a + (Γ a).bil (pd i F x) (pd j F x))

/-- Coordinate metric density. -/
def Mat.dens (g : Mat d) : ℝ := √|g.det|

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
