module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Recognition.Recognition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Scan.Result

/-!
# Rounding second moments
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Recognition

theorem goal : Goal canonical := by
  exact Scan.recognizes

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Recognition
