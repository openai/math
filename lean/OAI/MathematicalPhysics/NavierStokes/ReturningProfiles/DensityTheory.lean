module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4Flow
public import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Equation

/-!
# Strong evolution on H and density interface (Lemma 7.1)

We give H → H signatures for the inherited strong flow.
-/

open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace

/-- Strong lifespan. -/
abbrev lifeH (ν : ℝ) (f : H) : EReal := SobolevSolution.lifespan ν 1 f.val

/-- Strong solution at viscosity ν, totalized into H (see `coe_SH`).
For continuity at zero we use a nonnegative time. -/
def SH (ν t : ℝ) (f : H) : H :=
  Hsub.orthogonalProjectionOnto (SobolevSolution.solution ν 1 f.val (max t 0))

/-- The derivative of regular evolution has dense range. -/
class DenseTheory : Prop where
  /-- Lemma 7.1, last part. -/
  dense_fderiv {f : H} {t : ℝ} (ht : 0 < t) (hl : (t : EReal) < life (incl f)) :
    DenseRange (fderiv ℝ (fun x => S t (incl x)) f)

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles
