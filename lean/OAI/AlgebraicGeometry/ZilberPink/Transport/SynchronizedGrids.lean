module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.GridFamily
import OAI.AlgebraicGeometry.ZilberPink.Transport.GridConstruction
import OAI.AlgebraicGeometry.ZilberPink.Transport.SynchronizationTheorem
import OAI.AlgebraicGeometry.ZilberPink.Lengths.ArithmeticSampling
import OAI.AlgebraicGeometry.ZilberPink.Transport.GridEstimates.Existence
import OAI.AlgebraicGeometry.ZilberPink.Transport.Continuation.Synthesis
import OAI.AlgebraicGeometry.ZilberPink.Transport.ArithmeticCharts.Existence
import OAI.AlgebraicGeometry.ZilberPink.Transport.LocalStep.Theorem

/-!
Availability of a synchronized lineup.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport

theorem synchronizedGrids [Tangent.Current] : GridSynchronization :=
  receive (Protocol.sync_of
    (GridEstimates.carol (Transit.clippedMesh Transit.chartConditions LocalStep.walk))
    Lengths.sampling)

end OAI.AlgebraicGeometry.ZilberPink.Transport
