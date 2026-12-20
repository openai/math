module

public import OAI.NumberTheory.BSD.C04.Milestone

@[expose] public section

namespace OAI.NumberTheory.BSD.C04

class Advance [RFClosed] : Prop where
  step (X : Case) : Milestone X

end OAI.NumberTheory.BSD.C04
