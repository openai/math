module

public import OAI.NumberTheory.BSD.C14.Milestone
public import OAI.NumberTheory.BSD.C15.Milestone

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C15

class Advance : Prop where
  step (X : Case) : C14.Milestone X → Milestone X

end OAI.NumberTheory.BSD.C15
