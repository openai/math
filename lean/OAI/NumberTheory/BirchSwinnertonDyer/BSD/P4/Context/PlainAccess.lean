module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.PlainBasis.PlainBasis
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpectatorPlain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpectatorPlain

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context

lemma plainGauge_eq (C : Context) (D : C.R.Rect) :
    C.plainGauge D = PlainBasis.gauge C D := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
