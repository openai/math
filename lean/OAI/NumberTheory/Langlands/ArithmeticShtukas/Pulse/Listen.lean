module

public import OAI.NumberTheory.Langlands.EN.ReadingDefs
public import OAI.NumberTheory.Langlands.EN.Shift
public import OAI.NumberTheory.Langlands.LabelFinite

/-!
# Catalyst experiment
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab

variable {G : Geo finiteKit} {A : Lab finiteKit}

/-- Observe a digit signal in the sum of the catalyst and `z`.
Order: observation register, catalyst. -/
def listen (D : ALab finiteKit) (z : A → D) (x : State G D.lab) :
    State G (A.prod D.lab) :=
  push (shear D ⟨z, True.intro⟩).symm (0 ⊗ₑ x)

/-- Exact observation: catalyst released hot, yielding `y`. -/
def Heard (D : ALab finiteKit) (z : A → D) (t : ℝ)
    (x : State G D.lab) (y : State G A) : Prop :=
  heat (.snd ..) (listen D z x) t = y ⊗ₑ anchor G D.lab t

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
