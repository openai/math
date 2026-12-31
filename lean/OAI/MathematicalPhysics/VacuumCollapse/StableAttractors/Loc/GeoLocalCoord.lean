module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzADM

/-!
# Geometric Cauchy problem in coordinates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc

set_option autoImplicit false

@[expose] public section
noncomputable section

abbrev Field4 := X 4 → Mat 4

/-- Induced data on a time slice, for `Temporal` metric `g`. -/
def data (g : Field4) (t : ℝ) (x : X 3) : Mat 3 × Mat 3 :=
  (pullMetric (X.cons t) g x, second (X.cons t) g x (g (X.cons t x)).normal)

/-- Einstein equation at a point. -/
def Einstein (Λ : ℝ) (g : Field4) (x : X 4) : Prop :=
  ric g x = Λ • g x

/-- Time-orientation-preserving isometry condition at a point, in temporal charts. -/
structure Iso (g h : Field4) (f : X 4 → X 4) (x : X 4) : Prop where
  pull : pullMetric f h x = g x
  det : (jac f x).det ≠ 0
  future : ∀ v,
    Future (h (f x)) dtCov ((jac f x).mv v) ↔ Future (g x) dtCov v

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Loc
