module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Section
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VectorTensor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Obj.Vector
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Stacking

/-!
# External comparison in leg windows

`Apart.chart` gives the base Stack arrows on clear for disjoint groups of axes.
Also `Walk` (sensor tests) and `Spectator` (further results).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 Log SharedCat

variable {C : Context} {V W : WX C}

namespace Limb

variable (L M : V.Limb)

theorem joinMap_left_rays (d : L.wx.T) :
    ((L.joinMap M).left d).Rays M.wx.rays V.rays :=
  LegTwist.joinMap_left_rays _ _ _ _ _

theorem joinMap_right_rays (d : M.wx.T) :
    ((L.joinMap M).right d).Rays L.wx.rays V.rays :=
  LegTwist.joinMap_right_rays _ _ _ _ _

variable {L M}
variable {x : V.α → Wrd L.I} {y : V.α → Wrd M.I} {z : V.α → Wrd V.I}

/-- External comparison in leg windows. -/
noncomputable def Apart.chart (h : L.Apart M) (hx : L.wx.Valid x) (hy : M.wx.Valid y)
    (eq : L.joinWord M x y = z) :
    Stack h.tensor.day (L.joinMap M) (L.wx.XG (.clear _) x)
      (M.wx.XG (.clear _) y) (V.XG (.clear _) z) := by
  exact (h.chartPack hx hy eq).val

end Limb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
