module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.UnitStep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SensorWeft

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb
open P2

variable {C : Context} {W : WX C} {L M : W.Limb}
variable {x : W.α → Wrd L.I} {z : W.α → Wrd W.I}

/-- Comparing with a scalar unit spectator amounts to growing the window. -/
theorem Two.pt_unit (t : Two L M x (fun _ => 1) z) (g : Glass C.R) (hx : L.wx.Valid x)
    (p : Pt (L.wx.XG g x)) :
    (t.stack g hx).pt p (M.wx.unitPt g) = (L.step.txnToG g hx t.word).pt p := by
  exact t.unitImpl g hx p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb
