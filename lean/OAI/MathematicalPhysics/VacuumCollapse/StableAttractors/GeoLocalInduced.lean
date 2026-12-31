module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrame

/-!
# Induced data in coordinates
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

namespace CData

variable {P : Type}

def eval (d : CData P) (x : P) : Mat 3 × Mat 3 := (d.1 x, d.2 x)

def pull (φ : X 3 → X 3) (d : CData (X 3)) : CData (X 3) :=
  (pullMetric φ d.1, pullMetric φ d.2)

end CData

/-- First and second fundamental forms for a spacelike immersion
in the metric `g` with time orientation given by `τ`. -/
def induced (F : X 3 → X 4) (g : X 4 → Mat 4)
    (τ : X 4 → X 4 := fun _ => dtCov) : CData (X 3) :=
  (pullMetric F g,
    fun x => second F g x ((g (F x)).unitNormal (τ (F x)) (jac F x)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
