module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitGeometry

/-!
# Metric convergence for optical transmission
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

set_option autoImplicit false

/-- Station metric convergence (only order 3 needed here). -/
structure MetricCv (G : ℋ (X 4 → Mat 4)) (G₀ : X 4 → Mat 4) : Prop where
  regular : Ev (∃ C, Ray.Regular G C)
  limit : ∃ C, Ray.Regular G₀ C
  cv {x : ℋ (X 4)} {y : X 4} : Cv x y → CvJet 3 G x G₀ y

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit
