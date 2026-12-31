module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.Proof
public import OAI.MathematicalPhysics.NewtonianGravity.Five.Spectral
public import OAI.MathematicalPhysics.NewtonianGravity.Five.Weyl.Egorov
public import OAI.MathematicalPhysics.NewtonianGravity.Five.Kinetic.Tight
public import OAI.MathematicalPhysics.NewtonianGravity.Five.History.Proof
public import OAI.MathematicalPhysics.NewtonianGravity.Five.Geometry
public import OAI.MathematicalPhysics.NewtonianGravity.Five.Bridge

namespace OAI.MathematicalPhysics.NewtonianGravity.Five.System

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (S : System E)

/-- Successive observations. -/
public theorem historyTheory : S.HistoryTheory :=
  History.theory S.finiteTheory S.continuousAt_F

public theorem lifetimeEnergy : Spectral.Theory S :=
  Spectral.theory_of (fun _ => S.wellPosed) S.finiteTheory

end OAI.MathematicalPhysics.NewtonianGravity.Five.System
