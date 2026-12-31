module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ResonanceTuning.Score
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Attested
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RectificationPlate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StageElasticDrive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IZ


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.ResonanceTuning

open Analysis.AsymptoticField ElasticDrive
open scoped FastPack

variable [Scale] [Capacity]

section
variable [Plate] [Vacuum] [DirectMap] [Certificate]

/-- Engine input with mismatch cancellation and grating specification,
not mentioning targets (amplitude targets in `Matches`). -/
structure Tuned (w : Width) (i : Input) : Prop where
  input : i.OK w
  plate : i.gr.part Label.isD = -Plate.data
  programmed : Programmed w i.gr
  small : ‖(directSolve true i).mismatch‖ ≤ ‖A‖ * Real.exp (-0.2)
  exact : w = .narrow → (directSolve true i).mismatch = 0
  vanish : ∀ j : BL, ∑' q, Packet.rawK (directSolve true i).mismatch (j, q) = 0
  shining : w = .narrow → Shining i.Pk (Packet.kp i.gr)

end

/-- Allowed engine feed and wave-amplitude instructions. -/
def dom (w : Width) : Set (Feed × Score trios) :=
  {d | d.OK w tol} ×ˢ {s | s.Valid w}

protected class Solver where
  tune : Feed × Score trios → Input

export Solver (tune)

variable [Plate] [Vacuum] [DirectMap] [Certificate] [ResonanceTuning.Solver]

/-- The common solver respects the feed and matches amplitudes;
acts on analytic discs for either width. -/
protected class Law : Prop where
  rig (w) : RigOn tune (dom w)
  tuned {w a} (ha : a ∈ dom w) : Tuned w (tune a)
  feed {w a} (ha : a ∈ dom w) : (tune a).feed = a.1
  «matches» {w a} (ha : a ∈ dom w) : Matches a.2 (tune a).Pk

end HarmonicTransfer.ResonanceTuning

end

end OAI.MathematicalPhysics.NavierStokes
