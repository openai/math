module
public import OAI.NumberTheory.BSD.Case
public import OAI.NumberTheory.BSD.Curve
public import OAI.NumberTheory.BSD.C16.Pts

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C15

def Milestone (X : Case) : Prop :=
  HasPoints (ShaFiniteness.Defined X.E ⊥) X.a

end OAI.NumberTheory.BSD.C15
