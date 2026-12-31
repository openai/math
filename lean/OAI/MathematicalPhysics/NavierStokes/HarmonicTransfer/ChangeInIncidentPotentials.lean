module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AirFieldsOfIncidentPotential
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Common
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Exchange
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Reel
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Program.Codec
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MatchStatement

/-!
# Change in incident potentials on the two short segments

These are the through fields to add at the vacuum Schwarz step,
relative to the incidents already carried along in the frozen
long-time solution. Also seam identities for reconstruction in the
terminal archive (all segments). See Paper II A14/A16.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Slot Set ThroughLayer
open scoped Matrix Matrix.Norms.Elementwise FastCol FastPack

variable [Scale] [Params]

namespace Incident

open Match
variable {d : ℕ}

/-- Frozen long-time coefficients, including the multiplier
for reparametrizing time. -/
def reprise (y : Slow d) (t : 𝓡) : Col (VJet d) :=
  freezeSpeed t • (slow y).j (ThroughLayer.freeze t)

/-- Profile of the change in incident. -/
def diff (y : Slow d) (s : Segment) : Profile d :=
  match s with
  | .pre => ⟨fun t => y.pre (slot t) - reprise y t, fun _ => 0⟩
  | .full => ⟨fun t => (slow y).j t - reprise y t, (slow y).k⟩

end Incident

namespace Match.Slow

open Incident

variable {d : ℕ}

/-- Change of incident from the frozen long solution, on a short segment. -/
def change (y : Slow d) (s : Segment) := (diff y s).φ

/-- Change of incident on the air column. -/
def changeAir [EmissionCurve] (y : Slow d) (s : Segment) :=
  air s.skin (diff y s)

variable [Capacity]

/-- Regular return transferred down to the child port before encoding.
At diagnostic times this corresponds to the regular contribution of
the change on the full segment
(replay speed zero, so no subtraction of long contributions). -/
def returned (y : Slow degree) (t : 𝓡) :=
  Slot.down (slot t) (y.ret (slot t))

/-- Bore goal contribution. -/
def report (y : Slow degree) : Cap.Goal :=
  Program.writeGoal y.returned

end Match.Slow

namespace Incident

open Match

section Feedback
variable [EmissionCurve] [Capacity]

/-- Certification for the short solver: `good` air record, `clear` for
vacuum feedback (including overlap, blank interval, jet bounds), `wind` for
velocity bounds, and the bore-goal estimates (`cost`, `slow`, `reads`). -/
structure ChangeAirGood (y : Slow degree) : Prop where
  good (s : Segment) : Good s.skin (diff y s)
  norm (s) : ‖y.changeAir s‖ ≤ emitAmp
  clear : Schwarz.Clear y.changeAir
  wind (s : Segment) : s.WindBound (y.changeAir s) emitAmp
  cost : ‖y.report‖ ≤ scalePowerNorm (-3.25)
  slow (l) : Cap.Slow .wide (y.report l)
  reads : Program.Written y.returned

class ChangeAirLaw : Prop where
  good {y : Slow degree} : y.OK → ChangeAirGood y
  disc : RigOn Slow.changeAir {y : Slow degree | y.OK}
  report : RigOn Slow.report {y : Slow degree | y.OK}

end Feedback

/-! ## Stream identities -/

variable [EmissionCurve]
open ChamberSolution

/-- Stream records for the archive. The `spate_...` fields are
seam identities for the incident potential/velocity pair in lab coordinates. -/
class StreamLaw : Prop where
  slow {d I} {y : Slow d} : y.OK → Stream I y.veil
  trial {d I} {y : Trial d} : y.OK → I ⊆ slot ⁻¹' collar → Stream I y.veil
  spate_slow_zero {d} {y : Slow d} {t} (x) : y.OK → slot t ≤ onset → spate y.veil t x = 0
  spate_change {d} {y : Slow d} (h : y.OK) (t x) :
    spate y.veil t x =
      freezeSpeed t • spate y.veil (ThroughLayer.freeze t) x + spate (y.change .full) t x
  spate_trial {d} (y : Trial d) (t x) :
    spate y.veil t x = spate y.slow.veil t x + spate y.fast.veil t x
  spate_idle {d} {y : Trial d} {t} (x) : y.OK → y.fast = 0 ∨ t ≤ term kick →
    spate y.veil t x = spate y.slow.veil t x

end Incident
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
