module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Late.Late
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.PoleAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur.Goal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law.Goal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sato.Goal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern.Goal
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Monodromy.Answer
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Moment.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Recognition.Goal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Late

theorem goal : Goal canonical where
  pole := Pole.goal
  schur := Schur.goal
  law := Law.goal
  sato := Sato.goal
  pattern := Pattern.goal
  monodromy := Monodromy.goal
  autoTransfer := Auto.goal
  moment := Moment.goal
  recognition := Recognition.goal

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Late
