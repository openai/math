module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Realization.Links.StableCascade.Lifespan
public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Assembly
public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.ControlProof
public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Bootstrap
public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Events.Theorem
public import OAI.MathematicalPhysics.NavierStokes.ViscosityControl.Pulse.Local


open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

public section

namespace ViscosityControl

theorem first_singularities_of_stable : ConditionalEvents :=
  Events.conditionalEvents

theorem ray_alternation_of_stable : ConditionalRays :=
  Events.conditionalRays

end ViscosityControl

end

end OAI.MathematicalPhysics.NavierStokes
