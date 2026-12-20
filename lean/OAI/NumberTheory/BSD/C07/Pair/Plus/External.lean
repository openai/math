module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Act
public import OAI.NumberTheory.BSD.C07.Horiz.Linear
public import OAI.NumberTheory.BSD.C12.BLex.Split
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
public import OAI.NumberTheory.BSD.C06.Lex.Site
public import OAI.NumberTheory.BSD.C06.XP.Existence
public import OAI.NumberTheory.BSD.C06.XP.Stage
public import OAI.NumberTheory.BSD.AG.Pos.Diag
import OAI.NumberTheory.BSD.C12.BLex.XPExistence
import OAI.NumberTheory.BSD.C06.XP.Good
import OAI.NumberTheory.BSD.C12.BLex.WidthChange
import OAI.NumberTheory.BSD.C03.TensorMaps

/-!
# External product proofs
-/

noncomputable section

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

open AC.Bundle

variable [RFClosed]
variable {S : ArithSys} {E G : Geo} {cv ch : Color}
variable {κ η : Type} [Finite κ] [Finite η] {Y Z J : Scope}
variable {C : Coupled S E G cv ch κ η Y Z J}

public theorem Coupled.Valid.splitMap_eq [AG.stage.GradeAPI]
    (h : C.Valid) (x : BLex.CanBox₂ J C.V C.H) (a c) :
    C.splitMap a c = (C.yMap a ⊗ₕᵦ C.zMap c) ∘ᵦ
      (x.isBox.splitTo h.parts _ _ _ h.view.good_wt h.zvalid.good (C.wt_eq a c)).hom := by
  rw [Coupled.splitMap_def, x.boxSplitHom_eq h.parts _ _ _
    h.view.good_wt h.zvalid.good (C.wt_eq a c)]

section

variable [LexCogenAPI] [LexSiteAPI]
variable [LexMod.XPAPI] [LexMod.XPStageAPI] [AG.stage.GradeAPI] [AG.stage.PDDAPI]
variable [VerticalAPI] [Horiz.PlainAPI] [Horiz.DiagAPI] [Horiz.PlainLinear]

private theorem ambientLaw (h : C.Valid) : C.AmbientLaw := by
  have lh := Horiz.plain_isLinear S E ⟨_,h.uni⟩
  have x := h.parts.canBBox S.k h.linear_V lh
  refine ⟨lh,x,x.isBox.isLinear_left (h.parts.boxOK E) h.linear_V,
    x.isBox.over.goodPD h.parts h.goodPD_V h.goodPD_H,?_⟩
  intro a c hf
  rw [h.splitMap_eq x]
  exact ((x.isBox.splitTo h.parts _ _ _ h.view.good_wt h.zvalid.good (C.wt_eq a c)).trans
    ((h.yIso hf.vert).tens (h.zIso c))).obj.bijective

public theorem fillAmbientAPI : AmbientAPI where
  ambient := ambientLaw

end

variable [AmbientAPI] [AG.EncodeAPI] [AG.stage.GradeAPI]

private theorem splitMap_natural (h : C.Valid) {a b : κ → ℚ} {c d : η → ℚ}
    {s t} (hs : s ∈ marks E (C.view.wt b - C.view.wt a))
    (ht : t ∈ marks E (C.zwidth d - C.zwidth c))
    {f : (C.board a c).vert ⟶ᵦ (C.board b d).vert}
    {g : (C.board a c).horiz ⟶ᵦ (C.board b d).horiz}
    (hf : C.yMap b ∘ᵦ C.V.act _ _ s = f ∘ᵦ C.yMap a)
    (hg : C.zMap d ∘ᵦ C.H.act _ _ t = g ∘ᵦ C.zMap c) :
    C.splitMap b d ∘ᵦ C.F.act _ _ (s * t) = (f ⊗ₕᵦ g) ∘ᵦ C.splitMap a c := by
  rw [h.splitMap_eq h.box, h.splitMap_eq h.box, Hom.comp_assoc,
    h.box.isBox.splitTo_naturality h.parts
      _ _ _ h.view.good_wt h.zvalid.good (C.wt_eq a c)
      _ _ _ h.view.good_wt h.zvalid.good (C.wt_eq b d) _ _ hs ht,
    Hom.tens_comp_tens_assoc, hf, hg, Hom.tens_comp_tens_assoc]

variable [VerticalAPI] [MarkAPI]
variable [Horiz.PlainAPI] [Horiz.UnaryAPI] [Horiz.OKAPI] [Horiz.DiagAPI]

private theorem actLaw (h : C.Valid) : C.ActLaw where
  vert ha hb _ step _ hs := h.scored.slotMap_act C.B C.w ha hb step hs
  horiz step _ hs := Horiz.diag_act_single _ h.zdiag h.zdiag step hs
  y := by
    intro a b c ha hb y step s hs
    rw [Coupled.yOp]
    conv_lhs => rw [← mul_one s]
    apply splitMap_natural h
    · rwa [step.wt_sub]
    · rw [sub_self]
      exact one_mem_sections E true
    · exact h.scored.slotMap_act C.B C.w ha.vert hb.vert step hs
    · rw [BLex.act_one, Hom.comp_id, Hom.id_comp]
  z := by
    intro a c d _ _ j step s hs
    rw [Coupled.zOp]
    conv_lhs => rw [← one_mul s]
    apply splitMap_natural h
    · rw [sub_self]
      exact one_mem_sections E true
    · rwa [C.zwidth_sub step]
    · rw [BLex.act_one, Hom.comp_id, Hom.id_comp]
    · exact Horiz.diag_act_single _ h.zdiag h.zdiag step hs

public theorem fillCoupledActAPI : CoupledActAPI where
  acts := actLaw

end OAI.NumberTheory.BSD.C07
