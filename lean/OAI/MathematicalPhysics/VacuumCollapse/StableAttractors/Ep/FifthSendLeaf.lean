module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendWind
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token.Linear

/-!
# Ideal inputs at final gates

Linear-token deliveries of glyph payloads (or unit masks), plus a
drive profile on the designated slot of a doubled gate.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth
open Fifth.Send

/-- Address of a signal socket. -/
def isSignal (j : Addr) : Bool := j.head? == some 1

variable [Epoch] [Cur]

/-- Ink on final-gate input (width label `w`) corresponds to this physical
label at print, via screen correspondence. -/
def inkLabel (f : Fibre) (j : Addr) (w : X 3) : X 3 :=
  H.val⁻¹ • quartet.out.proj.mv ((((finalGate f).label j).screen finalScreen).mv w)

/-- Payload rule. -/
def inkPayload (f : Fibre) (j : Addr) (J : Glyph) : X 3 → ℂ :=
  if isSignal j then fun w => J (inkLabel f j w)
  else 1

def finalFeedPos (e : LF) (d : Profile) (f : Fibre) (n : ℤ)
    (F : Addr → X 3 → ℂ) (j : Addr) : Profile :=
  if j = driveLeaf then d
  else (senderToken f j).linear e n (F j)

def flashLeaves (e : LF) (d : Profile) (f : Fibre) (n : ℤ) (J : Glyph) :
    Addr → Profile :=
  finalFeedPos e d f n (fun j => inkPayload f j J)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
