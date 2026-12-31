module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdFillWedge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinEquation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Fill.Cavity.Seed

-- internal

/-!
# Nominal metric after filling (EFill)

`Ep.gStar` and the better controlled `Ep.template` are for use
through rim level 60. `wedge` is the actual wedge in Eulerian coordinates;
the full domain at each level is given by `work`.

The choices include a supported nonlinear correction. See
`Third.Fill.Nominal` for estimates.
-/

public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

/-- Nominal metric (`g_*`). -/
def gStar [Epoch] [Cur] : ER.TenF := /-impl-/
  narrow Fill.Cavity.roughG

/-- Regular template. -/
def template [Epoch] [Cur] : ER.TenF := /-impl-/
  narrow Fill.Cavity.roughT

/-- Nominal metric, raw version useful for exact identification. -/
def gRaw [Epoch] [Cur] : ER.TenF := /-impl-/
  Fill.Cavity.roughG

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
