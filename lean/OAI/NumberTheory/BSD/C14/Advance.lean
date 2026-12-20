module

public import OAI.NumberTheory.BSD.C13.Milestone
public import OAI.NumberTheory.BSD.C14.Milestone

@[expose] public section

namespace OAI.NumberTheory.BSD.C14

class Advance : Prop where
  step (X : Case) : C13.Milestone X → Milestone X

end OAI.NumberTheory.BSD.C14
