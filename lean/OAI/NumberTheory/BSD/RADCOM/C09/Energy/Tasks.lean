module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Statement
public import OAI.NumberTheory.BSD.RADCOM.HasOrder

/-!
# Energy tasks
-/

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

public class AnalyticInput : Prop where
  ramps {W : Curve} {a : ℕ} : HasOrder W a → RampLaw W.tr a

end OAI.NumberTheory.BSD.RADCOM.C09.Energy
