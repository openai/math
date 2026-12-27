module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Paint.Points
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SpectatorUnit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.To
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.WeftStep

/-! The unit representation in painted systems. -/

set_option maxHeartbeats 30000

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.CategoryTheory CategoryTheory SharedCat P2

variable {C : Context} {W V : WX C}

lemma unitPt_rel (W : WX C) (g : Glass C.R) :
    (W.unitRep g).RelVec (W.unitPt g).val Vec.one :=
  RepBy.Rel.symm (i := Iso.refl _) (RepBy.Rel.iso (W.unitRep g))

lemma Step.match_unit (s : W.Step V) : s.MatchTray W.unitTray V.unitTray := by
  constructor
  · rfl
  · simp

namespace Paint

variable {P Q R : Type*} [Category.{0} P] [Category.{0} Q] [Category.{0} R]
    [Preadditive P] [Preadditive Q] [Preadditive R]
    [HasVectors P] [HasVectors Q] [HasVectors R]

section

variable (p : W.Paint P) [Vec.Push p.f]

def unitPt : Pt (p.tray W.unitTray) :=
  (p.txn _ _).pt (W.unitPt _)

def unitRep : RepAt (p.tray W.unitTray) (.base W.ref) (vunit _) :=
  ((W.unitRep _).viaTxn (p.txn _ [])).post (Vec.pushIso p.f).symm

lemma unitPt_rel : p.unitRep.RelVec p.unitPt.val Vec.one :=
  RepBy.unit_viaTxn _ _ (W.unitPt_rel _)

lemma rel_unit :
    ((W.unitRep _).change p.f).Rel p.unitRep ((p.txn _ []).app (.base W.ref)).hom
      (Vec.pushIso p.f).inv := by
  have d := ((W.unitRep _).rel_viaTxn (p.txn _ [])).comp
    (RepBy.rel_post _ (Vec.pushIso p.f).symm)
  rw [Category.comp_id,Category.id_comp] at d
  exact d

variable (i : P ⥤ Q) [i.Additive] [Vec.Push i]

lemma next_unitPt : (p.nextTxn i _ []).pt p.unitPt = (p.extend i).unitPt :=
  (p.pt_extend i (ps := []) (W.unitPt _)).symm

lemma rel_unit_extend :
    (p.unitRep.change i).Rel (p.extend i).unitRep ((p.nextTxn i _ []).app (.base W.ref)).hom
      (Vec.pushIso i).inv := by
  let S := p.nextTxn i (fun _ => 1) []
  have d := S.rel_repIsoTo rfl p.unitRep (p.extend i).unitRep
  rw [S.repIsoTo_unit rfl p.unitPt_rel (p.extend i).unitPt_rel (p.next_unitPt i),
    Txn.appTo_rfl] at d
  exact d

end

namespace Along
variable {p : W.Paint P} {q : V.Paint Q} {s : W.Step V} {F : P ⥤ Q}
    [Vec.Push p.f] [Vec.Push q.f] [Vec.Push F] [F.Additive]
    (a : p.Along q s F) (h : a.Pointed)

include h

lemma txn_unitPt :
    (a.txn (W.blank_unit _) (V.blank_unit _) s.match_unit).pt p.unitPt = q.unitPt := by
  refine (a.txn_pt _ _ s.match_unit h (W.unitPt _)).trans (congrArg _ ?_)
  let g := Glass.clear C.R
  have d := ((s.slotTxnG_π (W.blank_unit g) (V.blank_unit g) s.match_unit).pt
    (W.unitPt g)).symm
  exact ((congrArg _ (Pt.ap_id (W.unitPt g)).symm).trans d).trans
    ((Pt.ap_id _).trans (s.pt_unit g))

lemma rel_unit (e : s.tm (.base W.ref) = .base V.ref) :
    (p.unitRep.change F).Rel q.unitRep
      ((a.txn (W.blank_unit _) (V.blank_unit _) s.match_unit).appTo e).hom
      (Vec.pushIso F).inv := by
  let S := a.txn (W.blank_unit _) (V.blank_unit _) s.match_unit
  have d := S.rel_repIsoTo e p.unitRep q.unitRep
  rw [S.repIsoTo_unit e p.unitPt_rel q.unitPt_rel (a.txn_unitPt h)] at d
  exact d

end Along

namespace Pair
variable {L M : W.Limb} {p : L.wx.Paint P} {q : M.wx.Paint Q} {r : W.Paint R}
  {K : BiAdd P Q R} [Vec.Push p.f] [Vec.Push q.f] [Vec.Push r.f] [Vec.Prod K]
  (a : Pair L M p q r K) (h : a.Pointed)
  (w : Limb.QWeft L M (.clear _) L.wx.unitTray M.wx.unitTray W.unitTray)

include h

lemma stack_unitPt : (a.stack w).pt p.unitPt q.unitPt = r.unitPt := by
  refine (a.stack_pt w h (L.wx.unitPt _) (M.wx.unitPt _)).trans (congrArg _ ?_)
  let x := L.wx.unitPt (.clear _)
  let y := M.wx.unitPt (.clear _)
  exact ((congrArg₂ _ (Pt.ap_id x).symm (Pt.ap_id y).symm).trans (w.pt_π x y)).trans
    ((Pt.ap_id _).trans (w.toWeft.pt_units _))

lemma rel_unit (e : L.joinMap M (.base L.wx.ref) (.base M.wx.ref) = .base W.ref) :
    (p.unitRep.day q.unitRep K).Rel r.unitRep ((a.stack w).appTo e).hom
      (Vec.prodIso K).inv := by
  let S := a.stack w
  have d := S.rel_repIsoTo e p.unitRep q.unitRep r.unitRep
  rw [S.repIsoTo_unit e p.unitPt_rel q.unitPt_rel r.unitPt_rel (a.stack_unitPt h w)] at d
  exact d

end Pair
end Paint
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
