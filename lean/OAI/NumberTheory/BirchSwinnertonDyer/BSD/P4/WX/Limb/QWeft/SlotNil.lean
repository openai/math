module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.TxnNil

/-!
# Slot operations with no cuts
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open P2 SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} {V W : WX C} {g : Glass C.R}
lemma Limb.QWeft.pt_nil {L M : W.Limb} {x y z}
    (w : L.QWeft M g ⟨x,[]⟩ ⟨y,[]⟩ ⟨z,[]⟩)
    (p : Pt (L.wx.XG g x)) (q : Pt (M.wx.XG g y)) :
    w.stack.pt p q = (w.toWeft.stack g).pt p q :=
  (congrArg₂ w.stack.pt (Pt.ap_id p).symm (Pt.ap_id q).symm).trans
    ((w.pt_π p q).trans (Pt.ap_id _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
