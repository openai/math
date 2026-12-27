module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SpectatorUnit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TxnG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SensorWeft

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open P2

variable {C : Context} {V W : WX C} (s : V.Step W) (g : Glass C.R)

theorem Step.pt_unit :
    (s.txnToG g (V.blank_unit g).valid (show _ = fun _ => 1 from rfl)).pt (V.unitPt g) =
      W.unitPt g := by
  exact s.unitImpl g

theorem unit_more (k : g.Over) :
    (W.moreX g k _).pt (W.unitPt g) = W.unitPt (g.trans k) := by
  exact W.unit_moreImpl g k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
