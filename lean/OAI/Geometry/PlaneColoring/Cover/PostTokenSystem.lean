module

public import OAI.Geometry.PlaneColoring.Cover.Token.PostPositions
public import OAI.Geometry.PlaneColoring.Cover.ProtectedSpokes
import OAI.Geometry.PlaneColoring.LocalCoverGeometry

/-!
# Assembling the post token system
-/

@[expose] public section

noncomputable section

open Filter Function Set _root_.Topology TopologicalSpace

namespace OAI.Geometry.PlaneColoring.Cover

open Token

variable (H : Cover) [H.Good] [H.HasParity] [H.Knots] [H.Shapes]

def post : Post where
  Token := ↥({s : H.Token | s.Posted})
  topology := inferInstance
  hausdorff := inferInstance
  secondCount := inferInstance
  totDisc := inferInstance
  locComp := closed_posted.locallyCompactSpace
  color s := s.val.color
  Pos s := s.val.Pos
  Occ s := s.val.Occ
  Firm s := s.val.Firm
  Center s := s.val.Center
  Edge s t := Step s.val t.val
  AA s t := AA s.val t.val
  nu s t := nu s.val t.val
  raw := H.M
  Outside := H.ground
  Tame := Calm H

  lc_color := lc_color.comp_continuous continuous_subtype_val
  isClosed_pos := closed_pos.preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  exists_pos s := Posted.exists_pos s.property
  pos_diam _ _ _ h h' := h.reach h' (nu_diag _)
  compact_over h := closed_posted.isClosedEmbedding_subtypeVal.isCompact_preimage (compact_pos h)

  isClosed_occ := closed_occ.preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  occ_pos _ _ := Occ.pos
  occ_unique _ _ _ hs ht e := Subtype.ext (hs.at_color.unique ⟨ht.loc,e.symm⟩)
  occ_raw _ _ h := h.ext.mem
  raw_usc := by exact H.eventually_M_subset
  raw_card := H.card_le_four
  raw_dust _ hs := by exact H.fourfold_dust (fun x hx => (hs x hx).ge)
  raw_clean _ _ hc hn hs h := by
    obtain ⟨x,hx,hl⟩ := letter_arc H hc hn hs
    exact ⟨x,hx, Blocker.subset ⟨hl,h x hx⟩⟩

  occ_or_firm _ _ := Pos.occ_or_firm
  finite_firm_over h :=
    ((finite_firm (compact_pos h)).preimage Subtype.val_injective.injOn).subset
      (fun _ hs => ⟨hs.2,hs.1⟩)
  lc_firm_row := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun s => ?_
    exact ((continuous_subtype_val.tendsto s).eventually (lc_row.eventually_eq _)).mono
      fun _ h => funext fun t => congrFun h ⟨_, t.property⟩
  nu_symm _ _ := nu_symm _ _
  nu_color _ _ := nu_color
  nu_diag _ _ := nu_diag _
  reach _ _ _ _ _ hn h h' := h.reach h' hn

  edge_symm _ _ := Step.symm
  edge_ne _ _ h e := h.ne (congrArg Subtype.val e)
  edge_aa _ _ := Step.aa
  aa_symm _ _ _ := AA.symm
  aa_edge _ _ _ := AA.step
  aa_color _ _ _ := AA.color
  aa_firm _ _ _ := AA.firm
  aa_card _ _ _ := AA.card
  aa_notMem _ _ _ := AA.notMem
  aa_rule _ _ _ _ _ := AA.rule
  aa_rule_self _ _ _ _ _ _ h k := k.heavy h

  center_firm _ := Center.firm
  center_near _ t h hn := Subtype.ext (h.eq_of_near t.property hn)
  spoke_firm _ _ h e := (h.spoke e).1.symm.firm
  spoke_color _ _ h e := (h.spoke e).2.1
  spoke_noncenter _ _ h e := (h.spoke e).2.2
  spoke_rule _ _ _ _ h e f ha hb hc := Subtype.ext (h.rule e f ha hb hc)
  spoke_opposite _ _ h e := by
    obtain ⟨v,hv,hu⟩ := h.opposite e
    exact ⟨⟨v,hv.1.symm.posted⟩, hv, fun _ hw => Subtype.ext (hu _ hw)⟩
  spoke_protected _ _ _ _ _ h e a := (h.edge_protected e).heavy a

  tame_noCenter h _ := h.noCenter
  tame_spindle h _ _ hp ho := by
    obtain ⟨v,J,a,hv⟩ := h.spindle hp ho
    exact ⟨⟨v,a.step.symm.posted⟩, J, a, hv⟩

end OAI.Geometry.PlaneColoring.Cover
