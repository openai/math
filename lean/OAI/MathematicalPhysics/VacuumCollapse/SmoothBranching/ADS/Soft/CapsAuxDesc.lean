module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.CapsWind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Light
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APITail

/-!
# Auxiliary force

Description of the auxiliary packet in `SoftWind`.
It encodes the effect in the reduced system, to leading order,
of activating the auxiliary metric perturbation on the launch strip.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open RM Ultra Years Action Launch

section
open scoped FastInstances FastInstances.Normed

/-- Localization and regularity of the auxiliary force. -/
class Rosy [Request] [Design] [Scene] [Dial] [Aux] : Prop where
  aux_dyn (a : Hy Launch.Axle) (ha : Ev (‖a‖ ≤ m / M)) :
    Score 0.1 (aux a) ∧ Near (aux a) 0 ∧ Micro.OBall puff (full 1) (aux a) ‖a‖

end

variable [Request] [Design] [Scene] [RawKit] [Vac] [Dial] [Motives]

class AuxDesc [Aux] : Prop where
  eq [UIdx] (a) : aux a =
    freeU† (clipError (fun p => Strip.flare (Geo.linLight a) (foldTime p.1, p.2)))

@[instance_reducible]
def makeAux : Aux where
  aux a := freeU† (clipError (fun p => Strip.flare (Geo.linLight a) (foldTime p.1, p.2)))

theorem makeAuxDesc : letI := makeAux; AuxDesc :=
  letI := makeAux
  ⟨fun _ => rfl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Soft.makeAux SmoothBranching.ADS.Soft.makeAuxDesc

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft
