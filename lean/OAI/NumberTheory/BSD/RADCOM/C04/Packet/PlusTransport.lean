module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Ops
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetLaw
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Cylinder
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.IsoCut
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.FanTools
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.API
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Ops.Plus
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.StdOps
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Plus
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Plus
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Part
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Plus
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Plus

/-!
# Direct sums of packet systems
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

section

variable {C : Sheet} {X Y X' Y' : C.Ob} {f f' : C.Arr} {u v u' v' : C.Cut}

private lemma box_lat (X X' : C.Ob) :
    LatMapOn ⊥ (X.full,X'.full) ⊥ (X ⊞ X').full
      (fun p : C.Cut × C.Cut => X.box X' p.1 p.2) where
  lo := Ob.box_bot_bot ..
  hi := Ob.box_full_full ..
  inf _ _ := Ob.box_inf ..
  sup _ _ := Ob.box_sup ..

private lemma box_map_le (hf : f :ₒ X ⟶ Y) (hf' : f' :ₒ X' ⟶ Y')
    (h : f.map u ≤ v) (h' : f'.map u' ≤ v') :
    (f ⊞ f').map (X.box X' u u') ≤ Y.box Y' v v' := by
  rw [hf.map_plus_box hf']
  exact Ob.box_mono _ _ h h'

private lemma box_inf (hf : f :ₒ X ⟶ Y) (hf' : f' :ₒ X' ⟶ Y')
    (h : u ⊓ f.im = ⊥) (h' : u' ⊓ f'.im = ⊥) :
    Y.box Y' u u' ⊓ (f ⊞ f').im = ⊥ := by
  rw [Arr.im_plus, hf.tgt,hf'.tgt, ← Ob.box_inf, h,h', Ob.box_bot_bot]

end

variable {W : Coh} {P : GoodSet} {E : Curve}

namespace Sheet.Table

lemma IsRFPacket.plus [W.Zonal] {X X' : W.C.RF} {a : ℝ} {σ σ' τ : W.RFPacket E}
    (h : X.IsRFPacket P a σ) (h' : X'.IsRFPacket P a σ')
    (t : X.WeakRF P) (t' : X'.WeakRF P)
    (e : ∀ B w g b, τ B w g b =
      (W.η.ob (X.S B w)).box (W.η.ob (X'.S B w)) (σ B w g b) (σ' B w g b)) :
    (X ⊞ X').IsRFPacket P a τ := by
  have se (p : Nat.Primes) {d} (hd : 0 ≤ d) (B w g b) :
      (X ⊞ X').specPacket p d τ B w g b =
      ((W.place p).red d (X.S B w)).box ((W.place p).red d (X'.S B w))
        (X.specPacket p d σ B w g b) (X'.specPacket p d σ' B w g b) := by
    rw [specPacket, S_plus, e]
    exact ((W.extended p).dom ⟨t.bundle_S .., ((h.fan _ _).mem ..).2⟩).spec_box hd
      ((W.extended p).dom ⟨t'.bundle_S .., ((h'.fan _ _).mem ..).2⟩)
  have plus (p : Nat.Primes) (d B w) :=
    (W.place p).red_plus d ((t.bundle_S B w).live _) ((t'.bundle_S B w).live _)
  constructor
  · intro B w
    rw [S_plus, W.η.ob_plusT]
    exact ((h.fan B w).prod (h'.fan B w)).map (box_lat ..) (fun _ _ => (e ..).symm)
  · intro p hp d hd B w
    rw [S_plus, plus]
    exact ((h.spec_fan hp hd B w).prod (h'.spec_fan hp hd B w)).map (box_lat ..)
      (fun _ _ => (se p hd ..).symm)
  · intro B p u v g b
    rw [slot_plus, rad_plus, W.η.arr_plusT, e,e]
    exact box_map_le (W.η.arr_on ((t.valid.slot _).rad ..))
      (W.η.arr_on ((t'.valid.slot _).rad ..)) (h.map_rad ..) (h'.map_rad ..)
  · intro B C w g b
    rw [res_plus, W.η.arr_plusT, e,e]
    exact box_map_le (W.η.arr_on (t.valid.res ..)) (W.η.arr_on (t'.valid.res ..))
      (h.map_res ..) (h'.map_res ..)
  · intro p d B C n hp hd al nt S g g' sends w b
    have tx := X.cross_on p d B C w
    have tx' := X'.cross_on p d B C w
    have tp := W.project_on S ((W.place p).red d (X.S B w))
    have tp' := W.project_on S ((W.place p).red d (X'.S B w))
    rw [se p hd, se p hd, t.cross_plus t' hp hd al.cross, S_plus, plus,
      W.project_plus S ((W.place p).local_red hd _) ((W.place p).local_red hd _),
      Arr.plus_comp_plus (tp.tgt.trans tx.src.symm) (tp'.tgt.trans tx'.src.symm)]
    exact box_map_le (tx.comp tp) (tx'.comp tp')
      (h.map_cross hp hd al nt sends ..) (h'.map_cross hp hd al nt sends ..)

end Sheet.Table

namespace PacketRF

variable {s : Finset ℕ} {A : HMat ℕ} {v : QRow ℕ} {c c' : ℝ}

section Raw
variable [W.Here] [W.RRegular P] (q q' : PacketRF W P E)

lemma plus_wall : (q.plus q').toWallRep = q.toWallRep.plus q'.toWallRep := rfl

lemma plus_rf (A) : (q.plus q').rf A = q.rf A ⊞ q'.rf A := (W.rack P).table_plus ..

lemma plus_S (A B w) : (q.plus q').S A B w = q.S A B w ⊞ q'.S A B w :=
  (W.vertex P (.slot B w)).ob_plusT ..

lemma plus_gS (A B w) : (q.plus q').gS A B w = q.gS A B w ⊞ q'.gS A B w :=
  (W.gv P (.slot B w)).ob_plusT ..

lemma plus_cut (A B w v g b) :
    (q.plus q').cut A B w v g b =
      (q.gS A B w).box (q'.gS A B w) (q.cut A B w v g b) (q'.cut A B w v g b) := rfl

variable {q q'}

lemma Typed.plus (t : q.Typed s) (t' : q'.Typed s) : (q.plus q').Typed s where
  wall := t.wall.plus t'.wall
  le _ _ _ _ _ _ := by rw [plus_gS]; exact Ob.box_le_full ..

lemma Typed.plus_spec (t : q.Typed s) (t' : q'.Typed s)
    (a : (WallDom.rat s).Valid A) (hv : PacketRow s v)
    (p : Nat.Primes) {d} (hd : 0 ≤ d) (B w g b) :
    (q.plus q').spec p d A B w v g b =
      ((W.place p).red d (q.S A B w)).box ((W.place p).red d (q'.S A B w))
        (q.spec p d A B w v g b) (q'.spec p d A B w v g b) := by
  rw [spec, plus_S]
  exact ((W.extended p).dom ⟨q.bundle_S .., t.le a hv ..⟩).spec_box hd
    ((W.extended p).dom ⟨q'.bundle_S .., t'.le a hv ..⟩)

private lemma red_plus (p : Nat.Primes) (d j) (f g : (W.R P).Arr) :
    (W.place p).redArr d ((W.vertex P j).arr (f ⊞ g)) =
      (W.place p).redArr d ((W.vertex P j).arr f) ⊞ (W.place p).redArr d ((W.vertex P j).arr g) := by
  rw [Map.arr_plusT]
  apply (W.place p).redArr_plus <;>
    simp only [Map.src_arr, Map.tgt_arr] <;> exact (W.bundle_vertex ..).live _

end Raw

section Qualitative
variable [W.Zonal] [W.RRegular P] {q q' : PacketRF W P E}

lemma Core.plus (h : q.Core s c) (h' : q'.Core s c') : (q.plus q').Core s (c+c') where
  wall := h.wall.plus h'.wall
  le := (h.typed.plus h'.typed).le
  packet a pd hv := by
    rw [plus_rf]
    exact (h.packet a pd hv).plus (h'.packet a pd hv)
      (q.rf_laws _).toWeakRF (q'.rf_laws _).toWeakRF (fun _ _ _ _ => rfl)
  map_wall a hp hv B w _ _ := by
    rw [plus_wall, WallRep.plus_d, Map.arr_plusT]
    exact box_map_le ((W.gv P (.slot B w)).arr_on (h.typed.wall.on a hp))
      ((W.gv P (.slot B w)).arr_on (h'.typed.wall.on a hp))
      (h.map_wall a hp hv ..) (h'.map_wall a hp hv ..)
  inf a pd hv rt ht up B w _ := by
    rw [plus_wall, WallRep.plus_into, Map.arr_plusT]
    have dc := WallDom.axes_closed s false
    exact box_inf
      ((W.gv P (.slot B w)).arr_on (h.typed.wall.into dc a (hv.step 0 rt ht)))
      ((W.gv P (.slot B w)).arr_on (h'.typed.wall.into dc a (hv.step 0 rt ht)))
      (h.inf a pd hv rt ht up ..) (h'.inf a pd hv rt ht up ..)
  inf_spec a pd hv rt ht up p d hp hd B w _ := by
    rw [h.typed.plus_spec h'.typed a hv p hd, plus_wall, WallRep.plus_into, red_plus]
    have dc := WallDom.axes_closed s false
    exact box_inf
      ((W.place p).redArr_on d
        ((W.vertex P (.slot B w)).arr_on (h.typed.wall.into dc a (hv.step 0 rt ht))))
      ((W.place p).redArr_on d
        ((W.vertex P (.slot B w)).arr_on (h'.typed.wall.into dc a (hv.step 0 rt ht))))
      (h.inf_spec a pd hv rt ht up hp hd ..) (h'.inf_spec a pd hv rt ht up hp hd ..)

lemma Laws.plus (h : q.Laws s c) (h' : q'.Laws s c') : (q.plus q').Laws s (c+c') where
  toCore := h.toCore.plus h'.toCore
  fam a pd diag B w := by
    rw [plus_gS]
    exact ((h.fam a pd diag B w).prod (h'.fam a pd diag B w)).map (box_lat ..)
      (fun _ _ _ _ => rfl)
  pair a pd diag hi hj ne hz _ _ _ _ _ _ hb hb' := by
    rw [plus_cut,plus_cut,plus_cut, ← Ob.box_sup]
    exact Ob.box_mono _ _ (h.pair a pd diag hi hj ne hz _ _ _ _ hb hb')
      (h'.pair a pd diag hi hj ne hz _ _ _ _ hb hb')

lemma basic_plus (h : q.Basic s c) (h' : q'.Basic s c') : (q.plus q').Basic s (c+c') where
  toLaws := h.toLaws.plus h'.toLaws
  reg a hv := by
    intro B w g b rb
    rw [plus_rf, Table.S_plus]
    exact (h.reg a hv B w g rb).box (h'.reg a hv B w g rb)

end Qualitative

variable [W.Coords] [W.RRegular P] {q q' : PacketRF W P E}

lemma mark_plus {T : Tower} [T.BasicLaws] {m m' : MarkMap T (W.R P)} {G D}
    (i : q.MarkedOn s G D m) (i' : q'.MarkedOn s G D m')
    (gc : (WallDom.rat s).MarkClosed G)
    (h : q.Core s c) (h' : q'.Core s c') :
    (q.plus q').MarkedOn s G D (m.plus m') where
  laws := i.laws.plus i'.laws (WallDom.axes_closed ..) gc h.typed.wall h'.typed.wall
  cover := i.cover.plus i'.cover gc i.laws.typed i'.laws.typed (h.wall.joint h'.wall)
  linear := i.linear.plus i'.linear
  map_cut a hg hf hv ok B w _ _ := by
    rw [MarkMap.plus, Map.arr_plusT]
    exact box_map_le
      ((W.gv P (.slot B w)).arr_on (i.laws.on a hg hf))
      ((W.gv P (.slot B w)).arr_on (i'.laws.on a hg hf))
      (i.map_cut a hg hf hv ok ..) (i'.map_cut a hg hf hv ok ..)

/-! ## Prices: distributivity -/

section
variable {C : Sheet} [C.Tensor] (X Y H : C.Ob)

private noncomputable def combine (p : C.Cut × C.Cut) : C.Cut :=
  (X.plusMul Y H).inv.map ((X * H).box (Y * H) p.1 p.2)

private lemma dist_on :
    (X.plusMul Y H).inv :ₒ X * H ⊞ Y * H ⟶ (X ⊞ Y) * H := by wt

private lemma combine_lat :
    LatMapOn ⊥ ((X * H).full,(Y * H).full) ⊥ ((X ⊞ Y) * H).full (combine X Y H) :=
  (iso_lat (dist_on ..) (X.iso_plusMul Y H).inv).comp (box_lat ..)

private lemma combine_mul [C.Rectangle] {u v w} (hu : u ≤ X.full) (hv : v ≤ Y.full)
    (hw : w ≤ H.full) :
    combine X Y H (u * w, v * w) = X.box Y u v * w := by
  change (X.plusMul Y H).inv.map ((X * H).box (Y * H) (u * w) (v * w)) = _
  have i := X.iso_plusMul Y H
  rw [i.map_inv, ← Ob.map_plusMul_box hu hv hw]
  apply i.mono.comap_map
  rw [(X.plusMul_on ..).src]
  exact Cut.mul_le_full (Ob.box_le_full ..) hw

private lemma combine_codim [C.Length] {u v} (hu : u ≤ (X * H).full) (hv : v ≤ (Y * H).full) :
    ((X ⊞ Y) * H).codim (combine X Y H (u,v)) =
      (X * H).codim u + (Y * H).codim v :=
  (iso_codim (dist_on ..) (X.iso_plusMul Y H).inv (Ob.box_le_full ..)).trans
    (Ob.codim_box hu hv)

end

lemma Typed.plus_gridCut (t : q.Typed s) (t' : q'.Typed s)
    {r : GridTest E} (hr : r.Valid s) :
    (q.plus q').gridCut s r =
      (q.gS r.A r.B r.B.mass).box (q'.gS r.A r.B r.B.mass) (q.gridCut s r) (q'.gridCut s r) := by
  refine (t.transport_gridCut₂ t' hr (f := fun p => (q.gx r).box (q'.gx r) p.1 p.2)
    ?_ (fun _ _ _ _ => rfl)).symm
  rw [gx, gx, gx, plus_gS]
  exact box_lat ..

private lemma plus_vx (r : DBTest E) : (q.plus q').vx r = q.vx r ⊞ q'.vx r :=
  q.plus_gS ..

private lemma plus_res (r : DBTest E) (h) :
    (q.vx r).box (q'.vx r) (q.resKer r h) (q'.resKer r h) = (q.plus q').resKer r h := by
  rw [resKer,resKer,resKer,plus_rf,Table.res_plus,W.η.arr_plusT,Arr.ker_plus,
    (W.η.arr_on ((q.rf_laws _).valid.res ..)).src,
    (W.η.arr_on ((q'.rf_laws _).valid.res ..)).src]

variable [JetLaw]

private lemma plus_dbCut (t : q.Typed s) (t' : q'.Typed s)
    {r : DBTest E} (hr : r.Valid s) :
    (q.plus q').dbCut r =
      combine (q.vx r) (q'.vx r) (hx W r) (q.dbCut r,q'.dbCut r) := by
  symm
  refine t.transport_dbCut₂ t' hr ?_ _ (plus_res r) (fun _ _ => rfl) ?_ ?_
  · rw [ambient,ambient,ambient,plus_vx]
    exact combine_lat ..
  · intro _ _ hu hv
    exact combine_mul _ _ _ hu hv le_rfl
  · intro g b
    rw [combine_mul _ _ _ le_rfl le_rfl (jcut_le ..), plus_vx, Ob.box_full_full]

lemma price_plus (h : q.Basic s c) (h' : q'.Basic s c')
    {r : PRTest E} (hr : r.Valid s) :
    (q.plus q').price s r = q.price s r + q'.price s r := by
  cases r with
  | grid r =>
    rw [price, price, price, gridPrice,gridPrice,gridPrice,
      h.typed.plus_gridCut h'.typed hr, plus_S, Coh.qdeg, Coh.qdeg, Coh.qdeg,
      W.d_plus, gS,gS, (h.grid_reg hr).deg_box (h'.grid_reg hr)]
    abel
  | db r =>
    change ((q.plus q').ambient r).codim ((q.plus q').dbCut r) = _
    rw [ambient, plus_vx, plus_dbCut h.typed h'.typed hr]
    exact combine_codim _ _ _ (q.dbCut_le r) (q'.dbCut_le r)

end PacketRF
end OAI.NumberTheory.BSD.RADCOM
