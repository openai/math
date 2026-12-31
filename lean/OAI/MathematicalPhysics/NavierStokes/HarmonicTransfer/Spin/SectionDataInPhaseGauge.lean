module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Base
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.SpinJetsAndGateCondition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CoreActive

/-!
# Section data in phase gauge

Paper II A9.5/A10. Specification on packet solutions at the exit section
where the kernel analysis of the wake begins.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Spin

open Analysis.AsymptoticField BroadInversion.Ray
open scoped FastPack FastCol

variable [Scale]

/-- Full phase lift at the exit section. -/
def exit (f : Qpkt) (x : Exit) : 𝓡 :=
  cre (Packet.lift f ((((x.t, Bs / 2), x.y), x.q), x.φ))

/-- Given the momentum `s` and mass `m` of a compact-speed bank:
estimates and nondegeneracy of momentum throughout occupied points. -/
def Ready (b : Bank) (s m : Qpkt) : Prop :=
  ∀ x : Exit, x.t ∈ timeTile.dom → x.y ∈ yBand.dom → x.q ∈ qBand.dom →
    exit m x ≠ 0 → Exits b (exit s) x

open ElasticDrive

variable [Base] [GratingSpectrum] [Vacuum] [Ride.Solver] [Reference]

/-- The exit conclusion of our A9.5, on the tuned reference solution of the Engine. -/
class Law : Prop where
  ready (b : Bank) : Ready b (origin.spin b) ((origin.kit b).m (origin.run false b))

end HarmonicTransfer.Spin

end

end OAI.MathematicalPhysics.NavierStokes
