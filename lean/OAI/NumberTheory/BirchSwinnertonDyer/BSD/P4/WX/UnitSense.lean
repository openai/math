module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SpectatorUnit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.One
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SensorWeft

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open P2 Log
variable {C : Context} (W : WX C)

lemma test_unit (s : W.Probe) :
    ((W.scan (W.blank_unit (.clear _)).valid).test s).pt (W.unitPt (.clear _)) = s.sense.unitPt := by
  exact W.test_unitImpl s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
