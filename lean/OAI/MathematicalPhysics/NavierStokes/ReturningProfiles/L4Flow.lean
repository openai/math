module
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.VelocitySpaces
public import OAI.Analysis.Volterra.Equation


open OAI.Analysis
open scoped NormEstimates

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace

namespace L4

def kernel (t s : ℝ) : Tensor2 →L[ℝ] E :=
  -stokesE (t - s)

def flux (_ : ℝ) (u : E) : Tensor2 :=
  outerE u u

def free (f : E) (t : ℝ) : E :=
  heatE t f

end L4

/-- A mild solution launched from `f`, on `[0,T]`. -/
abbrev Solves (f : E) (T : ℝ) (u : ℝ → E) :=
  Volterra.Solves 0 T L4.kernel L4.flux (L4.free f) u

/-- Mild lifespan. -/
@[no_expose]
def life (f : E) : EReal :=
  Volterra.life 0 L4.kernel L4.flux (L4.free f)

/-- Mild evolution on `[0, life f)`. (On negative times, return the initial datum.) -/
@[no_expose]
def S (t : ℝ) (f : E) : E :=
  Volterra.sol 0 L4.kernel L4.flux (L4.free f) (max t 0)

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
