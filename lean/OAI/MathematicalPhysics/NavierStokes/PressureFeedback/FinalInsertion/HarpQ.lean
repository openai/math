module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.ChamberCriterion
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Agenda
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.ApertureScript

/-!
# The Q chamber at K

The leading pair of slot scripts. Their chamber criterion
uses a relative rate: `rootStrain` converts relative frame
speed to true speed.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set NonlinearStack
open Real (exp)
open scoped FastCol

open MovingDomain Cadence
open BufferedCylinder (Day)
open scoped Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params]

variable [Room]

class Harp where
  relay : Chamber Room.world 16

export Harp (relay)

variable [Stage] [Gates] [InsertionBounds] [Harp]

/-- Static Q licenses. -/
class CastTicket [LaunchLabels.Address] [BufferedCylinder.Day]
    [Act] [Material.Farm] : Prop where
  start : relay.start = 0
  shore : relay.shore ⊆ (⋃ i, (Station.beacon i).U) ∪ ⋃ i, (Station.ordinary i).U
  base : relay.base = root
  flat (i) : i < 2 → (relay.booth i).small = 0
  ticket (dark) : relay.Ticket (flag dark) (p.B 812.2) cupFee 2
  voices (i) : i < 2 → ∀ z ∈ (flag false).S, ‖(relay.booth i).reed.v z‖ ≤ Real.exp (p.B 806)

/-- Reference symmetric strain. -/
def rootStrain (p : SymbolAlgebra.Pt (Fin 19)) : AsymptoticMatrix3 :=
  MovingDomain.frame (MovingDomain.dot InsertionBounds.base.Y) (p.1, p.2.1) *
    (MovingDomain.frame InsertionBounds.base.Y (p.1, p.2.1))⁻¹

omit [Stage] [Gates] [Harp] in
lemma root_correct [Opened] {q : SymbolAlgebra.Pt (Fin 19)}
    (hp : q ∈ Room.world.S) (h : (MovingDomain.frame InsertionBounds.base.Y (q.1, q.2.1)).det = 1) :
    (Room.world.pathF q.2 root q.1).1 = MovingDomain.frame InsertionBounds.base.Y (q.1, q.2.1) ∧
    (Room.world.pathF q.2 root q.1).2 + rootStrain q * (Room.world.pathF q.2 root q.1).1 =
      MovingDomain.frame (MovingDomain.dot InsertionBounds.base.Y) (q.1, q.2.1) := by
  have a : (Room.world.pathF q.2 root q.1).1 = _ := Opened.root_eq q hp
  have b : (Room.world.pathF q.2 root q.1).2 = 0 := rfl
  refine ⟨a, ?_⟩
  rw [b, zero_add, a, rootStrain, mul_assoc, Matrix.nonsing_inv_mul _ (h ▸ isUnit_one), mul_one]

/-- Criterion input: projector and width tests on each opening. -/
class OnStage : Prop where
  relay (dark) : Harp.relay.Offers (flag dark) (pantry dark) rootStrain (p.B 812.2) 2

/-- Criterion output: readiness, procession and walk. -/
class Concert : Prop where
  relay (dark) : Harp.relay.Show (flag dark) (pantry dark) terms rootStrain cupFee 2

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
