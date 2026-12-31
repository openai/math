module

public import OAI.Analysis.AsymptoticField.Representatives

/-!
# Cylindrical regions for potential flow

Two potential flows adjoin the vortex layer. "Vacuum" always refers to absence of vorticity.
In solving the exterior Neumann problem we first put an artificial Dirichlet boundary
condition at a very large radius R. We can do this for arbitrarily large choices of R.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField

class ExRad [Scale] where
  /-- Radius for the exterior Dirichlet boundary condition. -/
  R : 𝓡
  pos : 0 < R
  large : Real.exp 1e100 ≤ ‖R‖

theorem ExRad.big [Scale] [ExRad] : 1 < ‖ExRad.R‖ :=
  (Real.one_lt_exp_iff.mpr (by positivity : (0 : ℝ) < 1e100)).trans_le ExRad.large

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
