module
public import OAI.NumberTheory.BSD.C07.Pair.BoardAPI
public import OAI.NumberTheory.BSD.C07.Pair.One.Entry
public import OAI.NumberTheory.BSD.C04.Packet.TensorSpec
public import OAI.NumberTheory.BSD.C04.Slot.API
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.PanelSpec
public import OAI.NumberTheory.BSD.C07.Horiz.Packets.Spec

import OAI.NumberTheory.BSD.C07.Pair.Rooting.API
import OAI.NumberTheory.BSD.C07.Pair.HorizSplit
import OAI.NumberTheory.BSD.C04.Packet.Slot
import OAI.NumberTheory.BSD.C04.Slot.Point
import OAI.NumberTheory.BSD.C07.Horiz.Packets.Many
import OAI.NumberTheory.BSD.Central.Point.TensorMaps
import OAI.NumberTheory.BSD.C14.Box.Point
import OAI.NumberTheory.BSD.C03.NaryStrict

/-!
# The board supports pairing geometry

Use the vertical slot calculus for the first factor and independent horizontal
panels for the rest. Public instance obligation: `BoardAPI`.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits.EC
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen

namespace OAI.NumberTheory.BSD.C07.Board

theorem rank_horiz [Horiz.PktAPI] (S : ArithSys) {η : Type} [Fintype η] {c : η → ℚ}
    (hc : ∀ i, 0 < c i) : (horizObj S.coord c).rank = ∏ i, (c i : ℝ) := by
  rw [horizObj, AC.Bundle.rank_tensor]
  exact Finset.prod_congr rfl fun i _ => Horiz.rank_Z _ (hc i)

variable [RFClosed]
variable {S : ArithSys} {E : Geo} {κ η : Type} [Finite κ] [Finite η]
  {m : PktMode} (T : Board S E κ η)

open AC

theorem slot_dgood (b : Box) : T.obj.DGood (T.slot b) := by
  obtain ⟨U,h⟩ := T.vert.good_iff.mp ((T.X.R T.a).good_slotCut T.B T.w b)
  change T.vert.link.relCut U _ at h
  exact T.obj.good_iff.mpr ⟨U.cross ⊥, h.cross T.horiz.link.rel_bot⟩

variable [SlotAPI]

theorem slot_box {P : S.A.Point} (hP : P.Good (S.goodEnv E).place) :
    BoxLaw T.B (T.slotAt P) := by
  have h := (T.X.pre T.a).boxLaw_dspec hP T.B T.w
  constructor
  · intro b c hb hc
    rw [slot_pt, slot_pt]
    exact P.dbox_mono _ _ (h.mono hb hc) le_rfl
  · intro b c hb hc hbc
    rw [slot_pt, slot_pt, disjoint_iff, ← P.dbox_inf_left,
      disjoint_iff.mp (h.apart hb hc hbc), P.dbox_bot_left]
  · intro b hb
    rw [slot_pt, P.len_dbox_top_right, h.law hb, Obj.DCut.total_dcut,
      Obj.DCut.total_dcut, P.vol_obj, P.vol_obj, obj, Bundle.rank_tens]
    ring

variable {T}

section

variable [Horiz.PktPanelAPI] [LocalPanel.TensorAPI]

theorem gen_laws (ht : T.Valid m) : T.Laws m := by
  have H (i : η) :=
    horizPkt_localPanel S E (c := T.c) (Set.Subset.refl _) i (ht.pos i)
  exact {
    vLocal hu := (ht.vertLocal hu).left T.horiz
    hLocal i := (H i).right T.vert
    vv {_} {_} hu {i j} h := (ht.vertLocal (hu.column i)).comm_left
      (ht.vertLocal (hu.column j)) _ ((ht.frame hu).comm _ _ h)
    vh hu i := (ht.vertLocal hu).left_comm_right (H i)
    hh {i j} h := (H i).comm_right (H j) _
      (horizPkt_comm S E (Set.Subset.refl _) (ht.pos i) (ht.pos j) h)
    slot_v hu _ _ := (ht.vertLocal hu).left_stable _
      ((ht.frame (.single ht.pd hu)).stable_slotCut _ _ () _) _
    slot_h i _ _ := (H i).right_stable _ (H i).panel.stable_top _
    slot_good := T.slot_dgood
    box hP := T.slot_box hP
  }

end

theorem res_proof (ht : T.Valid m) {P : S.A.Point}
    (hP : P.Good (S.goodEnv E).place) {b} (hb : b ≤ T.B) :
    T.ResLaw m P hb := by
  let f := P.map ((T.X.R T.a).res hb T.w)
  have hf : Function.Surjective f := (T.X.pre T.a).res_point_surjective hP hb T.w
  have hi : Function.Surjective (P.obj T.horiz).id := Function.surjective_id
  have hs : P.dspec T.vert ((T.X.R T.a).slotCut T.B T.w b) = f.drange :=
    (T.X.pre T.a).dspec_slotCut hP hb T.w
  have hm : P.map (T.res hb) = P.tensHom f (P.obj T.horiz).id := by
    rw [res, P.map_tens, P.map_id]
  constructor
  · rw [hm]
    exact P.tensHom_surjective hf hi
  · intro c hc
    rw [hm, slot_pt, slot_pt, P.dmap_tensHom_id_dbox_top, P.dmap_dspec_epi hf,
      (T.X.pre T.a).toRLaw.res_slotCut hb hc]
  · intro u hu g d
    rw [hm, v_pt, v_pt, slot_pt, P.dmap_tensHom_id_dbox_top, ← P.dbox_inf_left, hs]
    congr 1
    rw [inf_comm]
    exact ((ht.frame (.single ht.pd hu)).point_res hP hb T.w ()).dmap_pkt g d
  · intro i g d
    rw [hm, h_pt, h_pt, slot_pt, P.dmap_tensHom_dbox_epi hf hi, Obj.Hom.id_dmap,
      Obj.Hom.dmap_top, ← P.dbox_inf, top_inf_eq, inf_top_eq, hs]

end OAI.NumberTheory.BSD.C07.Board

namespace OAI.NumberTheory.BSD.C07

variable [_root_.OAI.NumberTheory.BSD.RFClosed] [_root_.OAI.NumberTheory.BSD.SlotAPI]
  [_root_.OAI.NumberTheory.BSD.Horiz.PktAPI] [_root_.OAI.NumberTheory.BSD.Horiz.PktPanelAPI]
  [_root_.OAI.NumberTheory.BSD.LocalPanel.TensorAPI]
  [_root_.OAI.NumberTheory.BSD.C07.PairOneGood] [_root_.OAI.NumberTheory.BSD.C07.MultiLaw]
  [_root_.OAI.NumberTheory.BSD.C07.PairEntry]

public theorem boardAPI : BoardAPI where
  one := inferInstance
  multi := inferInstance
  input {S E κ η _ _ T m} ht := by
    refine ⟨Board.gen_laws ht, ?_, Board.res_proof ht⟩
    intro P hP u hu j τ
    obtain ⟨_,_,hx⟩ := ht.packets
    refine PairEntry.rich hx ht.pd hu hP (ht.pos j) τ
      (horizFocus S.coord T.c j) _ (fun _ _ => rfl) rfl ?_ rfl
    intro g d
    rw [dmap_horizFocus]
    rfl
  rank_horizObj := Board.rank_horiz

end OAI.NumberTheory.BSD.C07
