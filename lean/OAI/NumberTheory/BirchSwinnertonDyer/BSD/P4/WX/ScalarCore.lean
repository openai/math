module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.UnitImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb

/-!
# Scalar model comparisons in WX notation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open P2 Log

variable {C : Context} {V W : WX C} {L M : W.Limb}

namespace Step
variable (s : V.Step W)

lemma scalarSub (i) : (V.scalarAxes (s.r i)).Sub s.e (W.scalarAxes i) :=
  ((s.sub i).map phy).ord

abbrev scalarReidx :=
  C.R.frame.reidx V.scalarAxes s.r s.linLe.le s.linLe.lin

abbrev scalarGrow :=
  C.R.frame.fgrow W.b s.e s.scalarSub

abbrev scalarPt (p : Pt V.scalarMat) : Pt W.scalarMat :=
  s.scalarGrow.pt (s.scalarReidx.pt p)

end Step

namespace Limb.Apart
variable (h : L.Apart M)
include h

lemma scalarDisjoint (i) :
    Disjoint (L.wx.scalarAxes i).s (M.wx.scalarAxes i).s :=
  AxBlock.disjoint_ord (Set.disjoint_image_of_injective phy.injective (h i))

abbrev scalarStack :=
  C.R.frame.fstack W.b L.e M.e L.step.scalarSub M.step.scalarSub h.scalarDisjoint

end Limb.Apart
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
