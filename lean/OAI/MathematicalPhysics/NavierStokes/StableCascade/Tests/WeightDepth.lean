module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tests.Time
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Premiere
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacementNeck

/-!
# Matching times and weight to the preparations

See `Time` for the underlying hypertime interface.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Tests
open Analysis.AsymptoticField Set

/-! ### Ascent layer -/

section
open LayerGeneration

variable [Scale] [Premiere]

/-- Graph start and handoff, exact hypertimes. -/
class Cuts.Layer [Cuts] : Prop where
  g : tg = Hyper.mk fun i => (Premiere.program i).g
  i : ti = Hyper.mk fun i => (Premiere.program i).f

/-- The sharp through-price matches even in the ascent layer. -/
class Weight.Layer [Weight] [Cuts] : Prop where
  graph (t : RepresentativeSequence ℝ) (ht : Hyper.mk t ∈ Ico tg ti) :
    let r := Hyper.mk fun i => (Premiere.program i).R (t i)
    r.Moderate ∧ R13 (Hyper.mk t) = ‖r.col‖ ^ (1.3 : ℝ)

end

/-! ### Windings -/

open Cadence BufferedCylinder WindingPlacement

variable [Scale] [Params] [Day] [Act] [Encore] [Hall]

/-- Col times: handoff and the two gates. -/
class Cuts.Gates [Cuts] : Prop where
  i : ti.col = t2.gate nodeF
  v : tv.col = t2.gate nodeV
  b : tb.col = t1.gate nodeB

/-- Match the Nest depth after handoff (including through the virtual gate). -/
class Weight.Gates [Interlude] [Weight] [Cuts] : Prop where
  depth {t : Hyper ℝ} (ht : ti ≤ t) (hm : t.Moderate) :
    R13 t = d₂ true 0 t.col ^ (1.3 : ℝ)

end StableCascade.Tests

end

end OAI.MathematicalPhysics.NavierStokes
