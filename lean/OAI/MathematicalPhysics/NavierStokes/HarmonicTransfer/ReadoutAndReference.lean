module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.StageElasticDrive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Goal
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ReadingJetsThroughBore

/-!
# Aim, readout and reference

Our solver takes both engine feed corrections and a requested jet,
returning tuned input data for the engine. Jet guarantee here on the
**masked** solution: only bore data on the central region matter. For
the narrow layer we can solve again, without mask, on the same input.
For the wide layer, extending across the wake is a separate problem
around a narrow reference.

See also `Delivery` (tuning and trace guarantees) and `Solver`
(construction steps).
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale]

namespace Rectification

open ElasticDrive Cap

variable [Capacity]

/-- Solver providing engine input (see `AimLaw`, `ReadLaw`). -/
class Solver where
  aim : Feed × Goal → Input

export Solver (aim)

abbrev radius : ℝ := Real.exp (-1e6)

/-- Allowed requests with envelope width `w`. -/
def box (w : Width) : Set (Feed × Goal) :=
  {d | d.OK w radius} ×ˢ goalBox w

/-- Solver data are admissible, including prescribed feed, and respond rigidly. -/
class AimLaw [Solver] : Prop where
  input {w x} : x ∈ box w → (aim x).OK w
  feed {w x} : x ∈ box w → (aim x).feed = x.1
  rig (w) : RigOn aim (box w)

/-! ## Jet targeting guarantee -/

variable [Meters] [Shade]

/-- The jet readout for a converted bore flux equals bias plus target. -/
def Reads (f : Skt) (g : Cap.Goal) : Prop :=
  ∀ l, ∀ t ∈ timeTile.dom, -emissionTimescale / 2 ≤ t →
    cre (readProbe l f t) + (if l.i = 2 ∧ l.k = 0 then U else 0) =
    cre (Shade.bias l t) + cre (g l t)

variable [Vacuum]

def StateReads (s : State) : Cap.Goal → Prop :=
  Reads (ExteriorPotential.cvt .inner s.iY s.iF)

variable [DirectMap] [Solver]

/-- Jet targeting guarantee for the solver. -/
class ReadLaw : Prop where
  reads {w x} : x ∈ box w → StateReads (directSolve true (aim x)) x.2

end Rectification

namespace ElasticDrive

variable [Capacity] [Elastic] [DirectMap] [Rectification.Solver]
variable [Demand] [Reference]

/-- The reference: direct unmasked core data with nominal controls. -/
class ReferenceLaw : Prop where
  core : origin.Core false .narrow
  input : origin.input = Rectification.aim (0, Demand.target)
  feed : origin.feed = 0

end ElasticDrive

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
