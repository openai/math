module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pole.Pole
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.SchurGoal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law.Law
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Sato
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern.PatternGoal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy.Monodromy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto.Auto
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Moment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Recognition.Recognition

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Late

structure Goal (F : Framing) : Prop where
  pole : Pole.Goal F
  schur : Schur.Goal F
  law : Law.Goal F
  sato : Sato.Goal F
  pattern : Pattern.Goal F
  monodromy : Monodromy.Goal F
  autoTransfer : Auto.Goal F
  moment : Moment.Goal F
  recognition : Recognition.Goal F

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Late
