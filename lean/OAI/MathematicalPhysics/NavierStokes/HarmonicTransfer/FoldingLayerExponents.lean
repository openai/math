module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Params

/-!
Coarse powers for Paper II A5. DA folds amplify by D, the power with
exponent `Ex.fold`. P with exponent `Ex.prefold` bounds losses through
DA entry. Stretch trim-control synthesis uses budgets through N, the much
smaller power with exponent `Ex.trim`.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField

variable [Scale] [p : Params]

abbrev Ex.fold := p.B 250
abbrev Ex.prefold := p.B 249
abbrev Ex.trim := p.S 212

/-- Norm of D-power. -/
abbrev de (x : ℝ) := Real.exp (Ex.fold * x)
/-- D-power. -/
abbrev ds (x : ℝ) := cpowN (Ex.fold * x)

/-- Norm of P-power. -/
abbrev pe (x : ℝ) := Real.exp (Ex.prefold * x)
/-- P-power. -/
abbrev ps (x : ℝ) := cpowN (Ex.prefold * x)

/-- Norm of trim-budget power. -/
abbrev Tip.te (x : ℝ) := Real.exp (Ex.trim * x)
/-- Trim-budget power. -/
abbrev Tip.ts (x : ℝ) := cpowN (Ex.trim * x)

abbrev Ex.trimFar := p.S 213

namespace Tip

/-- Maximal spatial rate for the frame. -/
abbrev maxRate := te 0.1
/-- Maximal spatial rate for imposed trim maps. -/
abbrev poseMax := te 0.01
/-- Far-field cutoff scale for the frame. -/
abbrev farScale := cpowN (-Ex.trimFar)

/-- Number of trim tiers. -/
def numTiers : ℕ := 40000

end Tip

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
