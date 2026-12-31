module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewDefs

/-!
# Field-valued plots
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View

set_option autoImplicit false

@[expose] public section
noncomputable section

variable {K : Scale} {E F : Type} [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- A curve through fields gives plots at each point. Ignores view weights. -/
def Plot (d : View K E) (m : PlotKind) (f : ℋ (ℝ → E → F)) : Prop :=
  ∀ x : ℋ E, d.has x → K.Plot m (fun t => f t x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View
