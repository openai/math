module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Ops
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Pin
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Places
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Ops.Strong
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Reflect
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.StrongLinear
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.PPCut
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.FanTools
import Mathlib.Tactic.MkIffOfInductiveProp

/-!
# Strong maps preserve and reflect the qualitative packet laws

Both directions are handled together by componentwise transport.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

namespace Sheet.Table

mk_iff_of_inductive_prop OAI.NumberTheory.BSD.RADCOM.Sheet.Table.IsRFPacket OAI.NumberTheory.BSD.RADCOM.Sheet.Table.rfPacket_iff

variable {W U : Coh} [W.Zonal] [U.Zonal]

open PacketRF

theorem WeakRF.isRFPacket_map_iff (F : W.Strong U) [F.Zonal]
    {X : W.C.RF} {P : GoodSet} (h : X.WeakRF P) {E : Curve} {a : ℝ}
    {σ : W.RFPacket E} {τ : U.RFPacket E}
    (le : ∀ B w g b, σ B w g b ≤ (W.η.ob (X.S B w)).full)
    (e : ∀ B w g b, τ B w g b = F.g.cut (σ B w g b)) :
    (F.c.table X).IsRFPacket P a τ ↔ X.IsRFPacket P a σ := by
  have host B w g b : W.Host (X.S B w) (σ B w g b) := ⟨h.bundle_S .., le ..⟩
  have se (p : Nat.Primes) {d} (hd : 0 ≤ d) (B w g b) :
      (F.c.table X).specPacket p d τ B w g b = F.c.cut (X.specPacket p d σ B w g b) := by
    rw [specPacket, S_table, e]
    exact ((F.place p).spec hd (host ..)).symm
  have sl (p : Nat.Primes) {d} (hd : 0 ≤ d) (B w g b) :
      X.specPacket p d σ B w g b ≤ ((W.place p).red d (X.S B w)).full :=
    (W.extended _).spec_le hd (host ..)
  rw [rfPacket_iff, rfPacket_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · iterate 2 apply forall_congr'; intro
    rw [S_table, F.eta_ob]
    exact isFan_map_iff (lat_cut ..) (inj_cut ..) bot_le
      (fun _ _ => ⟨bot_le, le ..⟩) (fun _ _ => (e ..).symm)
  · iterate 6 apply forall_congr'; intro
    rename_i p _ d hd _ _
    rw [S_table, ← (F.place p).red]
    exact isFan_map_iff (lat_cut ..) (inj_cut ..) bot_le
      (fun _ _ => ⟨bot_le, sl p hd ..⟩) (fun _ _ => (se p hd ..).symm)
  · iterate 6 apply forall_congr'; intro
    rw [slot_table, rad_table, F.eta_arr, e, e]
    exact pp_map_le_iff _ (W.η.arr_on ((h.valid.slot _).rad ..)) (le ..) (le ..)
  · iterate 5 apply forall_congr'; intro
    rw [res_table, F.eta_arr, e, e]
    exact pp_map_le_iff _ (W.η.arr_on (h.valid.res ..)) (le ..) (le ..)
  · iterate 15 apply forall_congr'; intro
    rename_i p d B C _ hp hd hBC _ S _ _ _ w _
    have tx := X.cross_on p d B C w
    have tp := W.project_on S ((W.place p).red d (X.S B w))
    rw [se p hd, se p hd, S_table, ← (F.place p).red, h.cross_map F hp hd hBC.cross,
      ← F.project S ((W.place p).local_red hd _), ← F.c.arr_compT (tp.tgt.trans tx.src.symm)]
    exact pp_map_le_iff _ (tx.comp tp) (sl p hd ..) (sl p hd ..)

end Sheet.Table

namespace PacketRF

mk_iff_of_inductive_prop OAI.NumberTheory.BSD.RADCOM.PacketRF.Core OAI.NumberTheory.BSD.RADCOM.PacketRF.core_iff
mk_iff_of_inductive_prop OAI.NumberTheory.BSD.RADCOM.PacketRF.Laws OAI.NumberTheory.BSD.RADCOM.PacketRF.laws_iff
mk_iff_of_inductive_prop OAI.NumberTheory.BSD.RADCOM.PacketRF.Basic OAI.NumberTheory.BSD.RADCOM.PacketRF.basic_iff
mk_iff_of_inductive_prop OAI.NumberTheory.BSD.RADCOM.PacketRF.MarkedOn OAI.NumberTheory.BSD.RADCOM.PacketRF.markedOn_iff
mk_iff_of_inductive_prop OAI.NumberTheory.BSD.RADCOM.PacketRF.Iso OAI.NumberTheory.BSD.RADCOM.PacketRF.iso_iff

variable [RFTransport] {W U : Coh} {P : GoodSet} {E : Curve}
    {s : Finset ℕ} {A : HMat ℕ} {v : QRow ℕ} {c : ℝ}

section Raw
variable [W.Here] [U.Here] [W.RRegular P] [U.RRegular P]
    (F : W.Strong U) [F.Here] (q : PacketRF W P E)

lemma map_wall : (q.map F).toWallRep = q.toWallRep.map (F.rf P) := rfl

lemma map_rf (A) : (q.map F).rf A = F.c.table (q.rf A) := F.rf_rf ..

lemma map_S (A B w) : (q.map F).S A B w = F.c.ob (q.S A B w) :=
  F.ob_vertex_rf P (.slot B w) _

lemma map_gS (A B w) : (q.map F).gS A B w = F.g.ob (q.gS A B w) :=
  F.ob_gv_rf P (.slot B w) _

lemma map_cut (A B w v g b) : (q.map F).cut A B w v g b = F.g.cut (q.cut A B w v g b) := rfl

variable {q}

lemma Typed.map (h : q.Typed s) : (q.map F).Typed s where
  wall := h.wall.map _
  le a hv _ _ _ _ := by rw [map_gS]; exact pp_le _ (h.le a hv ..)

lemma Typed.map_spec (h : q.Typed s) (a : (WallDom.rat s).Valid A) (hv : PacketRow s v)
    (p : Nat.Primes) {d} (hd : 0 ≤ d) (B w g b) :
    (q.map F).spec p d A B w v g b = F.c.cut (q.spec p d A B w v g b) := by
  rw [spec, map_S]
  exact ((F.place p).spec hd ⟨q.bundle_S .., h.le a hv ..⟩).symm

lemma iso_map_iff {q' : PacketRF W P E} {f : HMat ℕ → (W.R P).Arr}
    (t : q.Typed s) (t' : q'.Typed s)
    (hf : ∀ ⦃A⦄, (WallDom.rat s).Valid A → f A :ₒ q.X A ⟶ q'.X A) :
    (q.map F).Iso s (q'.map F) (fun A => (F.rf P).arr (f A)) ↔ q.Iso s q' f := by
  have dc := WallDom.axes_closed s false
  rw [iso_iff, iso_iff]
  apply and_congr
  · exact ⟨WallRep.iso_of_map _ dc t.wall t'.wall hf, fun i => i.map _ dc t.wall t'.wall⟩
  iterate 8 apply forall_congr'; intro
  rename_i a hv _ _ _ _
  rw [F.arr_gv_rf]
  exact pp_map_eq_iff _ ((W.gv ..).arr_on (hf a)) (t.le a hv ..) (t'.le a hv ..)

end Raw

section Qualitative
variable [W.Zonal] [U.Zonal] [W.RRegular P] [U.RRegular P]
    (F : W.Strong U) [F.Zonal] {q : PacketRF W P E}

lemma core_map_iff (t : q.Typed s) : (q.map F).Core s c ↔ q.Core s c := by
  have dc := WallDom.axes_closed s false
  rw [core_iff, core_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  · exact ⟨WallRep.isStd_of_map _ t.wall, fun w => w.map _⟩
  · exact iff_of_true ((t.map F).le) t.le
  · iterate 5 apply forall_congr'; intro
    rename_i a _ hv
    rw [map_rf]
    exact (W.isRF _).isRFPacket_map_iff F (t.le a hv) (fun _ _ _ _ => rfl)
  · iterate 10 apply forall_congr'; intro
    rename_i a hp hv _ _ _ _
    rw [map_wall, WallRep.map_d, F.arr_gv_rf]
    exact pp_map_le_iff _ ((W.gv ..).arr_on (t.wall.on a hp))
      (t.le a hv ..) (t.le (dc.step a hp) hv ..)
  · iterate 12 apply forall_congr'; intro
    rename_i a _ hv rt ht _ _ _ _
    rw [map_wall, WallRep.map_into, F.arr_gv_rf]
    exact pp_inf_iff _ ((W.gv ..).arr_on (t.wall.into dc a (hv.step 0 rt ht))) (t.le a hv ..)
  · iterate 16 apply forall_congr'; intro
    rename_i a _ hv rt ht _ p d _ hd _ _ _
    rw [map_wall, WallRep.map_into, F.arr_vertex_rf, ← (F.place p).redArr, t.map_spec F a hv p hd]
    exact pp_inf_iff _
      ((W.place p).redArr_on d ((W.vertex ..).arr_on (t.wall.into dc a (hv.step 0 rt ht))))
      ((W.extended p).spec_le hd ⟨q.bundle_S .., t.le a hv ..⟩)

lemma laws_map_iff (t : q.Typed s) : (q.map F).Laws s c ↔ q.Laws s c := by
  rw [laws_iff, laws_iff]
  refine and_congr (core_map_iff F t) (and_congr ?_ ?_)
  · iterate 6 apply forall_congr'; intro
    rename_i a _ _ _ _
    rw [map_gS]
    exact isFanFam_map_iff (lat_cut ..) (inj_cut ..) bot_le
      (fun _ hi _ _ => ⟨bot_le, t.le a (.axis hi) ..⟩) (fun _ _ _ _ => rfl)
  · iterate 19 apply forall_congr'; intro
    rename_i a _ _ hi hj ne hz _ _ _ _ _ _ _ _
    rw [map_cut,map_cut,map_cut, ← F.g.cut_sup]
    exact F.g.cut_le_cutT (t.le a (.pair hi hj ne hz) ..)
      (sup_le (t.le a (.axis hi) ..) (t.le a (.axis hj) ..))

lemma basic_map_iff (t : q.Typed s) : (q.map F).Basic s c ↔ q.Basic s c := by
  rw [basic_iff, basic_iff]
  refine and_congr (laws_map_iff F t) ?_
  unfold Table.RFPacketRat
  iterate 9 apply forall_congr'; intro
  rename_i a hv _ _ _ _ _
  rw [map_rf, Table.S_table]
  exact F.reg_iff (t.le a hv ..)

end Qualitative

variable [W.Coords] [U.Coords] [W.RRegular P] [U.RRegular P]

lemma mark_map_iff (F : W.Strong U) [F.Coords] {q : PacketRF W P E}
    {T : Tower} [T.BasicLaws] {m : MarkMap T (W.R P)} {G D}
    (gc : (WallDom.rat s).MarkClosed G) (t : q.Typed s) (mt : q.MarkTyped (.rat s) G m) :
    (q.map F).MarkedOn s G D (m.map (F.rf P)) ↔ q.MarkedOn s G D m := by
  have dc := WallDom.axes_closed s false
  rw [markedOn_iff, markedOn_iff]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · exact ⟨WallRep.markLaws_of_map _ dc gc t.wall mt, fun l => l.map _ dc gc t.wall⟩
  · exact ⟨WallRep.markCover_of_map _ gc mt, fun c => c.map _⟩
  · exact ⟨WallRep.markLinear_of_map _ gc.zero mt, fun l => l.map _⟩
  · iterate 13 apply forall_congr'; intro
    rename_i a hg hf hv _ _ _ _ _
    rw [MarkMap.map_apply, F.arr_gv_rf]
    exact pp_map_le_iff _ ((W.gv ..).arr_on (mt.on a hg hf))
      (t.le a hv ..) (t.le (gc.valid a hg) hv ..)

end PacketRF
end OAI.NumberTheory.BSD.RADCOM
