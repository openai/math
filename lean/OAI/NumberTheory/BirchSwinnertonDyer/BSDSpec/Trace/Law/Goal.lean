module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law.Law
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusFrame
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law.Conclusion

/-!
# Joint Frobenius law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law

theorem goal : Goal canonical := by
  exact conclusion

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Law
