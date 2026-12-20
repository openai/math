module

public import OAI.NumberTheory.BSD.AnalyticInput
public import OAI.NumberTheory.BSD.C04.Milestone
public import OAI.NumberTheory.BSD.C07.Milestone

public section

namespace OAI.NumberTheory.BSD.C07

class Advance [RFClosed] : Prop where
  step (X : Case) : AnalyticInput X.E X.a → C04.Milestone X → Milestone X

end OAI.NumberTheory.BSD.C07
