module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.ToGlass
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Station

/-!
# Defining equation for use within the leg implementation
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

theorem scan_eq {C : Context} (W : WX C) {x} (hx : W.Valid x) :
    W.scan hx = (scanPack hx).val := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
