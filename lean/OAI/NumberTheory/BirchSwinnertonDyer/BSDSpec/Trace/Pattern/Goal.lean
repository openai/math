module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern.PatternGoal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern.Obstruction

/-!
# Simultaneous abelian patterns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern

theorem goal : Goal canonical := by
  exact conclude

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pattern
