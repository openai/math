module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FourthInteriorLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthInteriorState

/-!
# Hessian for interior feedback (EAssign, EHits)

Variations treat the scale readings as an independent state variable, as
in `Fourth.Interior.Law`. First apply ordinary local Hessians of the
constraint and reduced equation. Then substitute mixed constraint
feedback: unlike gauge and scale, this feedback sees a nonlinear quantity
and thus has nonzero second variation.

In EHits' notation `M_z h` is the *negative* of the Hessian.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER

variable [Epoch] [Cur]
variable (s t : XState)

def crossC : VecF :=
  fun x => (jetStar x).hessC (varJet s.h s.M x) (varJet t.h t.M x)

/-- Mixed variation of the settings. -/
def crossFreeze : Frozen :=
  ⟨0, 0, -(law.ic (crossC s t))⟩

def crossF : TenF :=
  (fun x => (jetStar x).hessF (varJet s.h s.M x) (varJet t.h t.M x)) +
    frozenStar.varF gStar (crossFreeze s t) 0

/-- Cross term in the acceleration operator on states.
No other state terms: frame equation, scale reading, slot injection are all
linear in this Hessian calculation. -/
def crossState : XState :=
  State.field (crossF s t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
