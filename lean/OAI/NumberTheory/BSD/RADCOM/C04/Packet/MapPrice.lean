module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.MapTransport
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetLaw
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Cylinder
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.PPCut
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.API
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.LawMap
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

/-!
# Prices under strong maps
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.PacketRF
open Sheet

variable [RFTransport] {W U : Coh} {P : GoodSet} {E : Curve}
    [W.Coords] [U.Coords] [W.RRegular P] [U.RRegular P]
    (F : W.Strong U) [F.Coords] (q : PacketRF W P E)
    {s : Finset ℕ}

omit [RFTransport] [W.RRegular P] [U.RRegular P] in
private lemma map_hx (r : DBTest E) : F.g.ob (hx W r) = hx U r := by
  rw [hx, ← F.eta_ob, F.unary]

private lemma map_vx (r : DBTest E) : (q.map F).vx r = F.g.ob (q.vx r) :=
  q.map_gS ..

private lemma map_amb (r : DBTest E) : (q.map F).ambient r = F.g.ob (q.ambient r) := by
  rw [ambient, ambient, map_vx, F.g.ob_mulT, map_hx]

variable {q}

lemma Typed.map_gridCut (t : q.Typed s) {r : GridTest E} (hr : r.Valid s) :
    (q.map F).gridCut s r = F.g.cut (q.gridCut s r) := by
  refine (t.transport_gridCut hr ?_ (fun _ _ _ _ => rfl)).symm
  rw [gx,gx,map_gS]
  exact lat_cut ..

variable [JetLaw]

lemma Typed.map_dbCut (t : q.Typed s) {r : DBTest E} (hr : r.Valid s) :
    (q.map F).dbCut r = F.g.cut (q.dbCut r) := by
  symm
  refine t.transport_dbCut hr ?_ F.g.cut ?_ (fun _ _ => rfl) ?_ ?_
  · rw [map_amb]
    exact lat_cut ..
  · intro h
    rw [resKer, resKer, map_rf, Table.res_table, F.eta_arr, F.g.cut_kerT]
  · intro _ _
    rw [F.g.cut_mul, F.g.cut_fullT, map_hx]
  · intro g b
    rw [F.g.cut_mul, F.g.cut_fullT, map_vx, jcut, F.map_jet]

lemma price_map {c} (h : q.Basic s c) {r : PRTest E} (hr : r.Valid s) :
    (q.map F).price s r = q.price s r := by
  cases r with
  | grid r =>
    rw [price, price, gridPrice, gridPrice, h.typed.map_gridCut F hr, map_S,
      Coh.qdeg, Coh.qdeg, F.d, F.deg (h.grid_reg hr)]
  | db r =>
    change ((q.map F).ambient r).codim ((q.map F).dbCut r) =
      (q.ambient r).codim (q.dbCut r)
    rw [map_amb, h.typed.map_dbCut F hr, Ob.codim, Ob.codim,
      F.rk, F.g.len_cut (F.g.dom_all _) (q.dbCut_le r)]

end OAI.NumberTheory.BSD.RADCOM.PacketRF
