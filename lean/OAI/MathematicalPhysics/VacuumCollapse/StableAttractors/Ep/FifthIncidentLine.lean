module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamBase

/-!
# Printing variations

Convention for extracting scaled first Taylor coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

open Fifth
variable [Epoch]

/-- Allowed LF directions of variations at zero. -/
abbrev PrintDir (l : ℋ LF) : Prop :=
  LFGood z (-0.00099) l

section
variable [Cur]

def printGain : ℝ := K.val ^ (10 : ℝ)

/-- Arc realizing an LF direction. -/
def printLine (l : LF) (t : ℝ) : LF :=
  (t / printGain) • l

/-- Normalized linear coefficient (in plot settings, in powers)
of an operation on LF prescriptions. -/
def printVar {E : Type} [AddCommMonoid E] [SMul ℝ E] (l : LF) (g : LF → E) : E :=
  printGain • K.pcoeff .arc (fun t => g (printLine l t)) 1

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
