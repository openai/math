module

public import OAI.NumberTheory.BSD.C12.Milestone
public import OAI.NumberTheory.BSD.C13.Milestone

public section

namespace OAI.NumberTheory.BSD.C13

class Advance [RFClosed] : Prop where
  step (X : Case) : C12.Milestone X → Milestone X

end OAI.NumberTheory.BSD.C13
