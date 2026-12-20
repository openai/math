module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Full
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetLaw
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Cylinder
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.IsoCut
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Fundamentals
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.API
import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Map
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cross
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Basic
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Descend
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.StdOps
import OAI.NumberTheory.BSD.RADCOM.Cat.Conjugate
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic

/-!
# Isomorphic packet systems
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet

section

variable {C D : Sheet} {X Y X' Y' : C.Ob} {a b f f' : C.Arr}
    {u v u' v' : C.Cut}

private lemma square (F : C.Map D) [F.Total]
    (ta : a :ₒ X ⟶ X') (tb : b :ₒ Y ⟶ Y')
    (t : f :ₒ X ⟶ Y) (t' : f' :ₒ X' ⟶ Y')
    (e : b ⊚ f = f' ⊚ a) :
    F.arr b ⊚ F.arr f = F.arr f' ⊚ F.arr a := by
  rwₒ [← F.arr_compT, ← F.arr_compT, e]

private lemma square_le (e : b ⊚ f = f' ⊚ a)
    (eu : a.map u = u') (ev : b.map v = v') (h : f.map u ≤ v) :
    f'.map u' ≤ v' := by
  rw [← eu, ← ev, ← Arr.map_comp, ← e, Arr.map_comp]
  exact b.map_mono h

private lemma conj (F : C.Map D) [F.Total]
    (ta : a :ₒ X ⟶ X') (tb : b :ₒ Y ⟶ Y')
    (t : f :ₒ X ⟶ Y) (t' : f' :ₒ X' ⟶ Y')
    (ia : a.Iso) (ib : b.Iso) (e : b ⊚ f = f' ⊚ a) :
    Arr.Conj (F.arr a) (F.arr b) (F.arr f) (F.arr f') :=
  .of_eq (square F ta tb t t' e)
    ((F.arr_on t).tgt.trans (F.arr_on tb).src.symm)
    ((F.arr_on ta).tgt.trans (F.arr_on t').src.symm)
    (F.iso_arrT ia) (F.iso_arrT ib)

private lemma conj_inf (e : Arr.Conj a b f f')
    (eu : b.map u = u') (h : u ⊓ f.im = ⊥) :
    u' ⊓ f'.im = ⊥ := by
  rw [← eu, ← e.im, ← e.rightIso.mono.map_inf, h, b.map_bot]

end

variable {W : Coh} {P : GoodSet} {E : Curve}

private lemma spec_move [W.Here] {X Y} {f : W.C.Arr} {u v : W.G.Cut}
    (t : f :ₒ X ⟶ Y) (i : f.Iso) (e : (W.η.arr f).map u = v)
    (hx : W.Host X u) (y : W.Bundle Y)
    (p : Nat.Primes) {d} (hd : 0 ≤ d) :
    ((W.place p).redArr d f).map ((W.place p).spec d X u) =
      (W.place p).spec d Y v := by
  rw [← e]
  exact (((W.extended _).dom hx).spec_map_of_mono hd y t
    ((W.place p).iso_redArr d i).mono).symm

namespace Sheet.Table
open PacketRF

lemma IsRFPacket.of_iso [W.Zonal] {X Y : W.C.RF} {a : ℝ} {σ τ : W.RFPacket E}
    (h : X.IsRFPacket P a σ) (x : X.WeakRF P) (y : Y.WeakRF P)
    {m : SlotV → W.C.Arr} (t : X.IsHom Y m) (i : ∀ j, (m j).Iso)
    (e : ∀ B w g b, (W.η.arr (m (.slot B w))).map (σ B w g b) = τ B w g b) :
    Y.IsRFPacket P a τ := by
  have host B w g b : W.Host (X.S B w) (σ B w g b) :=
    ⟨x.bundle_S .., ((h.fan _ _).mem ..).2⟩
  have se (p : Nat.Primes) {d} (hd : 0 ≤ d) B w g b :
      ((W.place p).redArr d (m (.slot B w))).map (X.specPacket p d σ B w g b) =
      Y.specPacket p d τ B w g b :=
    spec_move (t.on _) (i _) (e ..) (host ..) (y.bundle_S ..) p hd
  constructor
  · intro B w
    exact (h.fan B w).map (iso_lat (W.η.arr_on (t.on (.slot B w))) (W.η.iso_arrT (i _))) (e B w)
  · intro p hp d hd B w
    exact (h.spec_fan hp hd B w).map
      (iso_lat ((W.place p).redArr_on d (t.on (.slot B w))) ((W.place p).iso_redArr d (i _)))
      (se p hd B w)
  · intro B p u v g b
    exact square_le (square W.η (t.on (.slot B u)) (t.on (.slot B v))
      ((x.valid.slot _).rad p u v) ((y.valid.slot _).rad ..) ((t.slot _).rad ..))
      (e ..) (e ..) (h.map_rad ..)
  · intro B C w g b
    exact square_le (square W.η (t.on (.slot B w)) (t.on (.slot C w))
      (x.valid.res ..) (y.valid.res ..) (t.res B C w))
      (e ..) (e ..) (h.map_res ..)
  · intro p d B C n hp hd al nt S g g' sends w b
    refine square_le ?_ (se p hd B w g b) (se p hd C w g' b) (h.map_cross hp hd al nt sends ..)
    have nat := W.project_natural S ((W.place p).local_red hd _) ((W.place p).local_red hd _)
      ((W.place p).redArr_on d (t.on (.slot B w)))
    rw [← Arr.comp_assoc, x.cross_nat hp hd al.cross y t w, Arr.comp_assoc, ← nat, Arr.comp_assoc]

end Sheet.Table

namespace PacketRF

variable {s : Finset ℕ} {A : HMat ℕ} {v : QRow ℕ} {c : ℝ}

namespace Iso

variable [W.Here] [W.RRegular P] {q q' : PacketRF W P E} {f : HMat ℕ → (W.R P).Arr}
    (i : q.Iso s q' f) (a : (WallDom.rat s).Valid A)
include i a

lemma table : (q.rf A).IsHom (q'.rf A) (fun j => (W.vertex P j).arr (f A)) :=
  (W.rack P).isHom_raw_of_on (i.wall.on a)

lemma iso_vertex (j : SlotV) : ((W.vertex P j).arr (f A)).Iso :=
  (W.vertex ..).iso_arrT (i.wall.iso a)

lemma on_gv (B w) :
    (W.gv P (.slot B w)).arr (f A) :ₒ q.gS A B w ⟶ q'.gS A B w :=
  (W.gv ..).arr_on (i.wall.on a)

lemma iso_gv (j : SlotV) : ((W.gv P j).arr (f A)).Iso :=
  (W.gv ..).iso_arrT (i.wall.iso a)

lemma spec_eq (t : q.Typed s) (hv : PacketRow s v)
    (p : Nat.Primes) {d} (hd : 0 ≤ d) (B w g b) :
    ((W.place p).redArr d ((W.vertex P (.slot B w)).arr (f A))).map
      (q.spec p d A B w v g b) = q'.spec p d A B w v g b :=
  spec_move ((i.table a).on _) (i.iso_vertex a _) (i.cut_eq a hv ..)
    ⟨q.bundle_S .., t.le a hv ..⟩ (q'.bundle_S ..) p hd

private lemma into {p : Wall ℤ} (hp : (WallDom.rat s).Step p)
    (t : q.Typed s) (u : q'.Typed s) {C : Sheet} (F : (W.R P).Map C) [F.Total] :
    Arr.Conj (F.arr (f (A - p.wt))) (F.arr (f A))
      (F.arr (q.into p A)) (F.arr (q'.into p A)) :=
  let dc := WallDom.axes_closed s false
  conj F (i.wall.on (dc.back a hp)) (i.wall.on a)
    (t.wall.into dc a hp) (u.wall.into dc a hp)
    (i.wall.iso (dc.back a hp)) (i.wall.iso a) (i.wall.into_comm dc a hp)

end Iso

section Qualitative
variable [W.Zonal] [W.RRegular P] {q q' : PacketRF W P E} {f : HMat ℕ → (W.R P).Arr}

lemma Core.iso (h : q.Core s c) (u : q'.Typed s) (i : q.Iso s q' f) : q'.Core s c where
  wall := i.wall.isStd h.wall u.wall
  le := u.le
  packet a pd hv := (h.packet a pd hv).of_iso (q.rf_laws _).toWeakRF
    (q'.rf_laws _).toWeakRF (i.table a) (i.iso_vertex a) (i.cut_eq a hv)
  map_wall a hp hv B w _ _ :=
    let av := (WallDom.axes_closed ..).step a hp
    square_le (square (W.gv P (.slot B w)) (i.wall.on a) (i.wall.on av)
      (h.typed.wall.on a hp) (u.wall.on a hp) (i.wall.comm a hp))
      (i.cut_eq a hv ..) (i.cut_eq av hv ..) (h.map_wall a hp hv ..)
  inf a pd hv rt ht up B w _ :=
    conj_inf (i.into a (hv.step 0 rt ht) h.typed u (W.gv P (.slot B w)))
      (i.cut_eq a hv ..) (h.inf a pd hv rt ht up ..)
  inf_spec a pd hv rt ht up p d hp hd B w _ := by
    have sq := i.into a (hv.step 0 rt ht) h.typed u (W.localV P (.slot B w) (W.place p) d)
    simp only [W.arr_localV] at sq
    exact conj_inf sq (i.spec_eq a h.typed hv p hd ..) (h.inf_spec a pd hv rt ht up hp hd ..)

lemma Laws.iso (h : q.Laws s c) (u : q'.Typed s) (i : q.Iso s q' f) : q'.Laws s c where
  toCore := h.toCore.iso u i
  fam a pd diag B w := (h.fam a pd diag B w).map
    (iso_lat (i.on_gv a B w) (i.iso_gv a _)) (fun _ hi _ _ => i.cut_eq a (.axis hi) ..)
  pair a pd diag hi hj ne hz _ _ _ _ _ _ hb hb' := by
    rw [← i.cut_eq a (.pair hi hj ne hz), ← i.cut_eq a (.axis hi),
      ← i.cut_eq a (.axis hj), ← Arr.map_sup]
    exact Arr.map_mono _ (h.pair a pd diag hi hj ne hz _ _ _ _ hb hb')

lemma basic_iso (h : q.Basic s c) (u : q'.Typed s) (i : q.Iso s q' f) : q'.Basic s c where
  toLaws := h.toLaws.iso u i
  reg a hv := by
    intro B w g b rb
    rw [packet, ← i.cut_eq a hv]
    exact (h.reg a hv B w g rb).map (q'.bundle_S ..) ((i.table a).on _)

end Qualitative

variable [W.Coords] [W.RRegular P] {q q' : PacketRF W P E} {f : HMat ℕ → (W.R P).Arr}

lemma mark_iso {T : Tower} [T.BasicLaws] {m m' : MarkMap T (W.R P)} {G D}
    (h : q.MarkedOn s G D m) (gc : (WallDom.rat s).MarkClosed G) (u : q'.Typed s)
    (i : q.Iso s q' f) (mu : q'.MarkTyped (.rat s) G m') (e : m.Intertwine (.rat s) G m' f) :
    q'.MarkedOn s G D m' where
  laws := i.wall.markLaws e (WallDom.axes_closed ..) gc u.wall mu h.laws
  cover := i.wall.markCover e gc mu h.cover
  linear := i.wall.markLinear e gc.zero mu h.linear
  map_cut a hg hf hv ok B w _ _ :=
    let av := gc.valid a hg
    square_le (square (W.gv P (.slot B w)) (i.wall.on a) (i.wall.on av)
      (h.laws.on a hg hf) (mu.on a hg hf) (e a hg hf))
      (i.cut_eq a hv ..) (i.cut_eq av hv ..) (h.map_cut a hg hf hv ok ..)

/-! ## Prices -/

lemma Iso.gridCut (i : q.Iso s q' f) (t : q.Typed s)
    {r : GridTest E} (hr : r.Valid s) :
    ((W.gv P (.slot r.B r.B.mass)).arr (f r.A)).map (q.gridCut s r) = q'.gridCut s r :=
  t.transport_gridCut hr (iso_lat (i.on_gv hr.valid ..) (i.iso_gv hr.valid _))
    (fun _ hi _ _ => i.cut_eq hr.valid (hr.row _ hi) ..)

private lemma Iso.resKer (i : q.Iso s q' f) {r : DBTest E} (hr : r.Valid s) (h) :
    ((W.gv P (.slot r.B r.w)).arr (f r.A)).map (q.resKer r h) = q'.resKer r h :=
  (conj W.η
    ((i.table hr.valid).on (.slot r.B r.w))
    ((i.table hr.valid).on (.slot (r.B.band.box h) r.w))
    ((q.rf_laws _).valid.res ..) ((q'.rf_laws _).valid.res ..)
    (i.iso_vertex hr.valid _) (i.iso_vertex hr.valid _)
    ((i.table hr.valid).res ..)).ker

variable [JetLaw]

lemma Iso.dbCut (i : q.Iso s q' f) (t : q.Typed s) {r : DBTest E} (hr : r.Valid s) :
    ((W.gv P (.slot r.B r.w)).arr (f r.A) * (W.η.ob (W.unary 0 r.c)).id).map (q.dbCut r)
      = q'.dbCut r := by
  let a := (W.gv P (.slot r.B r.w)).arr (f r.A)
  have on : a :ₒ q.vx r ⟶ q'.vx r := i.on_gv hr.valid ..
  have iso : a.Iso := i.iso_gv hr.valid _
  change (a * (hx W r).id).map (q.dbCut r) = _
  refine t.transport_dbCut hr ?_ a.map (i.resKer hr)
    (i.cut_eq hr.valid hr.row r.B r.w) ?_ ?_
  · exact iso_lat (on.mul (by wt)) (iso.mul (by wt))
  · intro z hz
    exact Arr.map_mul_id (on.src.symm ▸ hz) le_rfl
  · intro g b
    rw [Arr.map_mul_id (by rw [on.src]) (jcut_le ..),
      show a.map (q.vx r).full = (q'.vx r).full from (iso_lat on iso).hi]

lemma price_iso (h : q.Basic s c) (i : q.Iso s q' f)
    {r : PRTest E} (hr : r.Valid s) :
    q'.price s r = q.price s r := by
  cases r with
  | grid r =>
    change r.Valid s at hr
    have on := (i.table hr.valid).on (.slot r.B r.B.mass)
    have iso := i.iso_vertex hr.valid (.slot r.B r.B.mass)
    rw [price, price, gridPrice, gridPrice, ← i.gridCut h.typed hr]
    exact congrArg₂ (· - ·) (W.d_iso on iso).symm ((h.grid_reg hr).deg_map_of_iso on iso)
  | db r =>
    change r.Valid s at hr
    rw [price, price, dbPrice, dbPrice, ← i.dbCut h.typed hr]
    exact iso_codim ((i.on_gv hr.valid ..).mul (by wt))
      ((i.iso_gv hr.valid _).mul (by wt)) (q.dbCut_le r)

end PacketRF
end OAI.NumberTheory.BSD.RADCOM
