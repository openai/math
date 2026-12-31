module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Space
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.Definition
public import OAI.Analysis.AsymptoticField.ValuationHistory.Definition
public import OAI.Analysis.AsymptoticField.SeparatedParameters.Definition

/-!
# Payloads for Main return (wall) and late environment

Width stages advance across the layer endpoint. History entries need
only be used on the indicated phases.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade
open Set Filter Topology
open scoped FastVector ContDiff

namespace AmbientField

open Analysis.AsymptoticField RegularStages
variable [Scale] [p : Params]

/-- Torus size for chambers. -/
abbrev P := scalePower (p.S 218)

/-- Spatial radii for velocity representations. -/
abbrev radiusLow := scalePower (-p.S 211)
abbrev radiusHigh := scalePower (-p.B 500)

namespace Raw

abbrev Low (i) := Cad (SolG (radiusLow i) (P i))
abbrev High (i) := Cad (SolG (radiusHigh i) (P i))
abbrev Wall (i) := Low i × High i
abbrev WEnv (i) := Wall i × ℝ × Cad ℝ

end Raw

abbrev Low := VS.of (DCad (fun i => SolG (radiusLow i) (P i)))
abbrev High := VS.of (DCad (fun i => SolG (radiusHigh i) (P i)))

/-- Velocity entries for the two phases: before end of layer, then after.
Used on Main (including writing) for the return, or post-writing
as part of WEnv. -/
abbrev Wall := Low ×ₚ High

/-- Main post-writing environment (from activation to end).
Actual drift, relative viscosity, rate excess on the cavity. -/
abbrev WEnv := Wall ×ₚ VS.r ×ₚ VS.of (MCad 𝓡)

example : WEnv.raw = Raw.WEnv := rfl

/-- Prefix agreement in a slot. -/
structure Through (t : Hyper ℝ) (x y : WEnv.X) : Prop where
  low : EqOn x.1.1 y.1.1 (Ico 0 t)
  high : EqOn x.1.2 y.1.2 (Ico 0 t)
  viscosity : x.2.1 = y.2.1
  rate : EqOn x.2.2 y.2.2 (Ico 0 t)

end AmbientField

end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes
