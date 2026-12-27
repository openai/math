module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.ScalarCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SpectatorUnit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TxnG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.UnitAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.TxnPt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SensorWeft

/-!
# Compatibility of scalar comparison with base frame
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open P2 Log

variable {C : Context}

lemma scalar_unit_push (W : WX C) (g : Glass C.R) :
    (W.pushX g _).pt (W.ofScalar W.scalarUnit) = W.unitPt g := by
  rw [UnitImpl.push, ← W.unitRep_eq]
  rfl

lemma scalar_unit (W : WX C) :
    W.ofScalar W.scalarUnit = W.unitPt (.clear _) := by
  exact (W.moreX_id_pt (.clear _) _ _).symm.trans (W.scalar_unit_push _)

variable {V W : WX C} {L M : W.Limb}

lemma Step.pt_scalar (s : V.Step W) (p : Pt V.scalarMat) :
    (s.txnToG (.clear _) (.one _ V.allows) (show _ = fun _ => 1 from rfl)).pt
      (V.ofScalar p) = W.ofScalar (s.scalarPt p) := by
  exact s.scalarImpl p

lemma Limb.Weft.pt_scalar
    (w : Limb.Weft L M (fun _ => 1) (fun _ => 1) (fun _ => 1))
    (p : Pt L.wx.scalarMat) (q : Pt M.wx.scalarMat) :
    (w.stack (.clear _)).pt (L.wx.ofScalar p) (M.wx.ofScalar q) =
      W.ofScalar (w.apart.scalarStack.pt p q) := by
  exact w.scalarImpl p q

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
