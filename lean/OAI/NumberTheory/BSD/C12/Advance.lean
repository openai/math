module

public import OAI.NumberTheory.BSD.AnalyticInput
public import OAI.NumberTheory.BSD.C07.Milestone
public import OAI.NumberTheory.BSD.C12.Milestone

/-! # Through alignment -/

public section

namespace OAI.NumberTheory.BSD.C12

class Advance [RFClosed] : Prop where
  step (X : Case) : AnalyticInput X.E X.a → C07.Milestone X → Milestone X

end OAI.NumberTheory.BSD.C12
