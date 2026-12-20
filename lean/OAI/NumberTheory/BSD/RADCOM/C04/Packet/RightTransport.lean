module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Ops
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetLaw
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Cylinder
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.IsoCut
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.API
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Ops.Tensor
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Map
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Linear
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.ActionLength
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.PPCut
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Map

/-!
# Packet transport under tensor with a neutral bundle
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

variable {W : Coh} {P : GoodSet} {E : Curve}

namespace Sheet.Table
open PacketRF

theorem IsRFPacket.right [W.Zonal] {X : W.C.RF} {a : ℝ} {σ τ : W.RFPacket E}
    (h : X.IsRFPacket P a σ) (t : X.WeakRF P) {Z : W.C.Ob} (z : W.Neutral Z)
    (e : ∀ B w g b, τ B w g b = σ B w g b * (W.η.ob Z).full) :
    (X.right Z).IsRFPacket P a τ := by
  have := z.bundle.flat.flatCylinder
  have le B w g b := ((h.fan B w).mem g b).2
  have se (p : Nat.Primes) {d} (hd : 0 ≤ d) (B w g b) :
      (X.right Z).specPacket p d τ B w g b = X.specPacket p d σ B w g b * Z.full := by
    rw [specPacket, S_right, e]
    exact ((W.extended p).dom ⟨t.bundle_S .., le ..⟩).spec_mul_full hd z.bundle
  constructor
  · intro B w
    rw [S_right, W.η.ob_mulT]
    exact (h.fan B w).map (lat_cut (W.η.ob Z).tensorRight _) (fun _ _ => (e ..).symm)
  · intro p hp d hd B w
    rw [S_right, (W.place p).red_mul]
    exact (h.spec_fan hp hd B w).map (lat_cut Z.tensorRight _) (fun _ _ => (se p hd ..).symm)
  · intro B p u v g b
    rw [slot_right, rad_right, W.η.arr_mulT, W.η.arr_idT, e,e]
    exact pp_map_le (W.η.ob Z).tensorRight (W.η.arr_on ((t.valid.slot _).rad ..))
      (le ..) (h.map_rad ..)
  · intro B C w g b
    rw [res_right, W.η.arr_mulT, W.η.arr_idT, e,e]
    exact pp_map_le (W.η.ob Z).tensorRight (W.η.arr_on (t.valid.res ..)) (le ..) (h.map_res ..)
  · intro p d B C n hp hd hBC hnt S g g' sends w b
    have tx := X.cross_on p d B C w
    have tp := W.project_on S ((W.place p).red d (X.S B w))
    rw [se p hd, se p hd, t.cross_right z hp hd hBC.cross, S_right, (W.place p).red_mul,
      W.project_left S ((W.place p).local_red hd _), ← Arr.comp_mul_id (tp.tgt.trans tx.src.symm)]
    exact pp_map_le Z.tensorRight (tx.comp tp) ((h.spec_fan hp hd _ _).mem ..).2
      (h.map_cross hp hd hBC hnt sends ..)

end Sheet.Table

namespace PacketRF

variable {s : Finset ℕ} {A : HMat ℕ} {v : QRow ℕ} {c : ℝ}

section Raw
variable [W.Here] [W.RRegular P] (q : PacketRF W P E) (Y : W.N.Ob)

lemma right_wall : (q.right Y).toWallRep = q.toWallRep.map ((W.ract P).right Y) := rfl

lemma right_rf (A) : (q.right Y).rf A = (q.rf A).right Y.widen := W.rf_star ..

lemma right_S (A B w) : (q.right Y).S A B w = q.S A B w * Y.widen :=
  W.ob_vertex_star P (.slot B w) ..

lemma right_gS (A B w) : (q.right Y).gS A B w = q.gS A B w * W.νη.ob Y :=
  W.ob_gv_star P (.slot B w) ..

lemma right_cut (A B w v g b) :
    (q.right Y).cut A B w v g b = q.cut A B w v g b * (W.νη.ob Y).full := rfl

private lemma gv (i) (f : (W.R P).Arr) :
    (W.gv P i).arr (((W.ract P).right Y).arr f) =
      (W.gv P i).arr f * (W.νη.ob Y).id := by
  rw [Action.right_arr, W.arr_gv_star, Ob.widen_id, W.η.arr_idT]
  rfl

variable {q}

lemma Typed.right (t : q.Typed s) : (q.right Y).Typed s where
  wall := t.wall.map _
  le a hv _ _ _ _ := by rw [right_gS]; exact Cut.mul_le_full (t.le a hv ..) le_rfl

lemma Typed.right_spec (t : q.Typed s) (a : (WallDom.rat s).Valid A) (hv : PacketRow s v)
    (p : Nat.Primes) {d} (hd : 0 ≤ d) (B w g b) :
    (q.right Y).spec p d A B w v g b = q.spec p d A B w v g b * Y.widen.full := by
  rw [spec, right_S, right_cut]
  exact ((W.extended p).dom ⟨q.bundle_S .., t.le a hv ..⟩).spec_mul_full hd
    Y.widen_property.bundle

lemma iso_right {q' : PacketRF W P E} {f : HMat ℕ → (W.R P).Arr}
    (i : q.Iso s q' f) (t : q.Typed s) (u : q'.Typed s) :
    (q.right Y).Iso s (q'.right Y) (fun A => ((W.ract P).right Y).arr (f A)) where
  wall := i.wall.map _ (WallDom.axes_closed ..) t.wall u.wall
  cut_eq a hv _ _ _ _ := by
    rw [gv]
    exact pp_map_eq (W.νη.ob Y).tensorRight ((W.gv ..).arr_on (i.wall.on a))
      (t.le a hv ..) (i.cut_eq a hv ..)

end Raw

section Qualitative
variable [W.Zonal] [W.RRegular P] {q : PacketRF W P E} (Y : W.N.Ob)

lemma Core.right (h : q.Core s c) : (q.right Y).Core s (c * Y.rk) := by
  have t : q.Typed s := ⟨h.wall.laws.typed,h.le⟩
  constructor
  · rw [mul_comm]
    exact h.wall.map_scale _ (fun X => ((W.ract P).rk_star X Y).trans (mul_comm ..))
  · exact (t.right Y).le
  · intro A v a pd hv
    rw [right_rf]
    exact (h.packet a pd hv).right (W.isRF _).toWeakRF Y.widen_property (fun _ _ _ _ => rfl)
  · intro A v p a hp hv B w g b
    rw [right_wall, WallRep.map_d, gv]
    exact pp_map_le (W.νη.ob Y).tensorRight ((W.gv ..).arr_on (t.wall.on a hp))
      (t.le a hv ..) (h.map_wall a hp hv ..)
  · intro A v r a pd hv rt hr up B w g
    rw [right_wall, WallRep.map_into, gv]
    have on := t.wall.into (WallDom.axes_closed ..) a (hv.step 0 rt hr)
    exact pp_inf (W.νη.ob Y).tensorRight ((W.gv ..).arr_on on) (t.le a hv ..)
      (h.inf a pd hv rt hr up ..)
  · intro A v r a pd hv rt hr up p d hp hd B w g
    rw [t.right_spec Y a hv p hd, right_wall, WallRep.map_into, Action.right_arr,
      W.arr_vertex_star, Ob.widen_id, (W.place p).redArr_mul]
    have on := t.wall.into (WallDom.axes_closed ..) a (hv.step 0 rt hr)
    have := Y.widen_property.bundle.flat.flatCylinder
    exact pp_inf Y.widen.tensorRight
      ((W.place p).redArr_on _ ((W.vertex ..).arr_on on))
      (h.spec_le a hv p hd ..) (h.inf_spec a pd hv rt hr up hp hd ..)

lemma Laws.right (h : q.Laws s c) : (q.right Y).Laws s (c * Y.rk) where
  toCore := h.toCore.right Y
  fam a pd diag B w := by
    rw [right_gS]
    exact (h.fam a pd diag B w).map (lat_cut (W.νη.ob Y).tensorRight _) (fun _ _ _ _ => rfl)
  pair a pd diag hi hj ne hz _ _ _ _ _ _ hb hb' := by
    rw [right_cut,right_cut,right_cut, ← Cut.sup_mul_cut]
    exact mul_le_mul' (h.pair a pd diag hi hj ne hz _ _ _ _ hb hb') le_rfl

lemma basic_right (h : q.Basic s c) : (q.right Y).Basic s (c * Y.rk) where
  toLaws := h.toLaws.right Y
  reg a hv := by
    intro B w g b rb
    rw [right_rf, Table.S_right]
    exact (h.reg a hv B w g rb).mul Y.widen_property.bundle.reg_full

end Qualitative

lemma mark_right [W.Coords] [W.RRegular P] {q : PacketRF W P E}
    {T : Tower} {m : MarkMap T (W.R P)} {G D}
    (h : q.MarkedOn s G D m) (gc : (WallDom.rat s).MarkClosed G)
    (t : q.Typed s) (Y : W.N.Ob) :
    (q.right Y).MarkedOn s G D (m.right Y) where
  laws := h.laws.map _ (WallDom.axes_closed ..) gc t.wall
  cover := h.cover.map _
  linear := h.linear.map _
  map_cut a hg hf hv valid _ _ _ _ := by
    rw [MarkMap.right, MarkMap.map_apply, gv]
    exact pp_map_le (W.νη.ob Y).tensorRight ((W.gv ..).arr_on (h.laws.on a hg hf))
      (t.le a hv ..) (h.map_cut a hg hf hv valid ..)

/-! ## Prices: insert the extra factor before the horizontal one. -/

section
variable (X Z H : W.G.Ob)

private noncomputable def middle (u : W.G.Cut) : W.G.Cut :=
  (X.id * H.swap Z).map (u * Z.full)

private lemma middle_on : X.id * H.swap Z :ₒ X * H * Z ⟶ X * Z * H := by
  rw [mul_assoc, mul_assoc]
  wt

private lemma middle_iso : (X.id * H.swap Z).Iso :=
  X.iso_id.mul (H.iso_swap Z)

private lemma middle_lat : LatMapOn ⊥ (X * H).full ⊥ (X * Z * H).full (middle X Z H) :=
  (iso_lat (middle_on ..) (middle_iso ..)).comp (lat_cut Z.tensorRight _)

private lemma middle_mul {u v} (hu : u ≤ X.full) (hv : v ≤ H.full) :
    middle X Z H (u * v) = u * Z.full * v := by
  rw [middle, mul_assoc, Arr.map_id_mul hu, Ob.map_swap_mul hv le_rfl, mul_assoc]
  rw [Ob.src_swap]
  exact Cut.mul_le_full hv le_rfl

private lemma middle_codim {u} (hu : u ≤ (X * H).full) :
    (X * Z * H).codim (middle X Z H u) = (X * H).codim u * Z.rk := by
  rw [middle, iso_codim (middle_on ..) (middle_iso ..) (Cut.mul_le_full hu le_rfl),
    Ob.codim, Ob.codim, Ob.rk_mul, Cut.len_mul hu le_rfl, Ob.len_full, sub_mul]

end

variable [W.Coords] [W.RRegular P] {q : PacketRF W P E} (Y : W.N.Ob)

lemma Typed.right_gridCut (t : q.Typed s) {r : GridTest E} (hr : r.Valid s) :
    (q.right Y).gridCut s r = q.gridCut s r * (W.νη.ob Y).full := by
  refine (t.transport_gridCut hr (f := (· * (W.νη.ob Y).full)) ?_ (fun _ _ _ _ => rfl)).symm
  rw [gx,gx,right_gS]
  exact lat_cut (W.νη.ob Y).tensorRight _

private lemma right_vx (r : DBTest E) : (q.right Y).vx r = q.vx r * W.νη.ob Y :=
  q.right_gS ..

variable [JetLaw]

private lemma right_dbCut (t : q.Typed s) {r : DBTest E} (hr : r.Valid s) :
    (q.right Y).dbCut r = middle (q.vx r) (W.νη.ob Y) (hx W r) (q.dbCut r) := by
  symm
  refine t.transport_dbCut hr ?_ (· * (W.νη.ob Y).full) ?_ (fun _ _ => rfl) ?_ ?_
  · rw [ambient, ambient, right_vx]
    exact middle_lat ..
  · intro h
    rw [resKer,resKer,right_rf,Table.res_right,W.η.arr_mulT,W.η.arr_idT,Arr.ker_mul_id]
    rfl
  · intro z hz
    exact middle_mul _ _ _ hz le_rfl
  · intro g b
    rw [middle_mul _ _ _ le_rfl (jcut_le ..), right_vx, Ob.full_mul]

lemma price_right (h : q.Basic s c) {r : PRTest E} (hr : r.Valid s) :
    (q.right Y).price s r = q.price s r * Y.rk := by
  cases r with
  | grid r =>
    rw [price, price, gridPrice, gridPrice, right_S, h.typed.right_gridCut Y hr, Coh.qdeg, Coh.qdeg,
      W.d_mul' _ Y.widen_property.bundle, ← W.r_widen Y]
    rw [show W.νη.ob Y = W.η.ob Y.widen from rfl,
      (h.grid_reg hr).deg_mul_full Y.widen_property.bundle, Y.widen_property.eq]
    ring
  | db r =>
    change ((q.right Y).ambient r).codim ((q.right Y).dbCut r) = _
    rw [ambient, right_vx, right_dbCut Y h.typed hr, ← W.r_widen Y]
    exact middle_codim _ _ _ (q.dbCut_le r)

end PacketRF
end OAI.NumberTheory.BSD.RADCOM
