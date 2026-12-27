module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Stacking
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Stack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Stack

/-!
# Defining equation for use within the leg implementation
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Apart

open _root_.CategoryTheory CategoryTheory P2 SharedCat Log Leg

variable {C : Context} {W V U : WX C}

variable {L M : W.Limb} (h : L.Apart M)
variable {x y} (hx : L.wx.Valid x) (hy : M.wx.Valid y)

theorem chart_eq {z} (e : L.joinWord M x y = z) :
    h.chart hx hy e = (h.chartPack hx hy e).val := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Apart
