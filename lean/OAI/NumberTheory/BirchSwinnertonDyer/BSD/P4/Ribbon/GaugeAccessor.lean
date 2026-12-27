module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Choice.GaugeChoice
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Wide

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

theorem wire_def (r : Ribbon) (C : Context) :
    r.wire C = Choice.finalWire r C := by
  rfl

theorem basisB_def (r : Ribbon) (C : Context) (v k l) :
    r.basisB C v k l = Choice.band r C v k l := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
