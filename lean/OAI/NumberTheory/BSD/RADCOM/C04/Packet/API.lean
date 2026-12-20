module
public import OAI.NumberTheory.BSD.RADCOM.C04.Packet.Transport
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.MarkBasic

/-!
# Derived API for transport
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.PacketRF
open Sheet Arr

variable {W U : Coh} {P : GoodSet} {E : Curve} {s : Finset ℕ} {c c' K : ℝ} {T : Tower}

lemma Core.typed [W.Zonal] [W.RRegular P] {q : PacketRF W P E} (h : q.Core s c) :
    q.Typed s :=
  ⟨h.wall.laws.typed, h.le⟩

section Agreement
variable [W.Here] [W.RRegular P] {q q' q'' : PacketRF W P E} {f k : HMat ℕ → (W.R P).Arr}

lemma Agree.refl (q : PacketRF W P E) (s) : q.Agree s q :=
  ⟨.refl .., by intros; rfl⟩

lemma Agree.symm (h : q.Agree s q') : q'.Agree s q :=
  ⟨h.wall.symm, fun a v _ _ _ _ => (h.cut a v ..).symm⟩

lemma Agree.trans (h : q.Agree s q') (i : q'.Agree s q'') : q.Agree s q'' :=
  ⟨h.wall.trans i.wall, fun a v _ _ _ _ => (h.cut a v ..).trans (i.cut a v ..)⟩

lemma Agree.typed (h : q.Agree s q') (t : q.Typed s) : q'.Typed s where
  wall := h.wall.typed (WallDom.axes_closed ..) t.wall
  le a v B w g b := by
    rw [← h.cut a v]
    unfold gS S rf
    rw [← h.wall.X a]
    exact t.le a v ..

lemma Agree.iso (h : q.Agree s q') (t : q.Typed s) :
    q.Iso s q' (fun A => (q.X A).id) where
  wall := h.wall.iso t.wall
  cut_eq a v B w g b := by
    rw [Map.arr_idT, Ob.map_id, ← h.cut a v]
    exact inf_eq_left.mpr (t.le a v ..)

lemma Iso.refl (t : q.Typed s) : q.Iso s q (fun A => (q.X A).id) :=
  (Agree.refl ..).iso t

lemma Iso.congr (i : q.Iso s q' f)
    (e : ∀ ⦃A⦄, (WallDom.rat s).Valid A → f A = k A) : q.Iso s q' k where
  wall := i.wall.congr (WallDom.axes_closed ..) e
  cut_eq a v B w g b := by rw [← e a, i.cut_eq a v]

lemma Iso.trans (i : q.Iso s q' f) (j : q'.Iso s q'' k) :
    q.Iso s q'' (fun A => k A ⊚ f A) where
  wall := i.wall.trans j.wall
  cut_eq a v B w g b := by
    rw [Map.arr_compT _ ((i.wall.on a).tgt.trans (j.wall.on a).src.symm),
      map_comp, i.cut_eq a v, j.cut_eq a v]

lemma Iso.symm (i : q.Iso s q' f) (t : q.Typed s) (t' : q'.Typed s) :
    q'.Iso s q (fun A => (f A).inv) where
  wall := i.wall.symm (WallDom.axes_closed ..) t.wall t'.wall
  cut_eq a v B w g b := by
    rw [← i.cut_eq a v, ← map_comp, ← Map.arr_compT _ (by wt), (i.wall.iso a).inv_comp,
      (i.wall.on a).src, Map.arr_idT, Ob.map_id]
    exact inf_eq_left.mpr (t.le a v ..)

end Agreement

variable [Transport] [W.Coords] [W.RRegular P]
  {q q' : PacketRF W P E} {f : HMat ℕ → (W.R P).Arr}
  {G D} {m m' : MarkMap T (W.R P)}

lemma Full.iso (h : q.Full s c K) (t : q'.Typed s) (i : q.Iso s q' f) :
    q'.Full s c K where
  toBasic := h.toBasic.iso t i
  K_nonneg := h.K_nonneg
  priceBound _ r := (h.price_iso t i r).le.trans (h.priceBound r)

lemma Agree.basic (e : q.Agree s q') (h : q.Basic s c) : q'.Basic s c :=
  h.iso (e.typed h.typed) (e.iso h.typed)

lemma Agree.full (e : q.Agree s q') (h : q.Full s c K) : q'.Full s c K :=
  h.iso (e.typed h.typed) (e.iso h.typed)

lemma Agree.price (e : q.Agree s q') (h : q.Basic s c) {r : PRTest E} (hr : r.Valid s) :
    q'.price s r = q.price s r :=
  h.price_iso (e.typed h.typed) (e.iso h.typed) hr

lemma Agree.markedOn [T.BasicLaws] (e : q.Agree s q') (a : m.Agree (.rat s) G m')
    (p : (WallDom.rat s).MarkClosed G) (t : q.Typed s) (h : q.MarkedOn s G D m) :
    q'.MarkedOn s G D m' :=
  h.iso p t (e.typed t) (e.iso t) (a.typed p e.wall h.laws.typed) (a.intertwine h.laws.typed)

lemma Full.plus (h : q.Full s c K) (h' : q'.Full s c' K) :
    (q.plus q').Full s (c + c') K where
  toBasic := h.toBasic.plus h'.toBasic
  K_nonneg := h.K_nonneg
  priceBound _ r := by
    rw [h.price_plus h'.toBasic r, add_mul]
    exact add_le_add (h.priceBound r) (h'.priceBound r)

lemma Full.right (h : q.Full s c K) (Y : W.N.Ob) :
    (q.right Y).Full s (c * Y.rk) K where
  toBasic := h.toBasic.right Y
  K_nonneg := h.K_nonneg
  priceBound _ r := by
    rw [h.price_right Y r, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (h.priceBound r) Y.rk_nonneg

variable [RFTransport] [U.Coords] [U.RRegular P]
  (F : W.Strong U) [F.Coords]

lemma Basic.map (h : q.Basic s c) : (q.map F).Basic s c :=
  (Transport.basic_map_iff F h.typed).mpr h

lemma MarkedOn.map [T.BasicLaws] (h : q.MarkedOn s G D m)
    (p : (WallDom.rat s).MarkClosed G) (t : q.Typed s) :
    (q.map F).MarkedOn s G D (m.map (F.rf P)) :=
  (Transport.mark_map_iff F p t h.laws.typed).mpr h

lemma Iso.map (i : q.Iso s q' f) (t : q.Typed s) (t' : q'.Typed s) :
    (q.map F).Iso s (q'.map F) (fun A => (F.rf P).arr (f A)) :=
  (Transport.iso_map_iff F t t' (fun _ a => i.wall.on a)).mpr i

lemma Full.map (h : q.Full s c K) : (q.map F).Full s c K where
  toBasic := h.toBasic.map F
  K_nonneg := h.K_nonneg
  priceBound _ r := (h.price_map F r).le.trans (h.priceBound r)

lemma full_map_iff (t : q.Typed s) : (q.map F).Full s c K ↔ q.Full s c K := by
  refine ⟨fun h => ?_, Full.map F⟩
  have b := (Transport.basic_map_iff F t).mp h.toBasic
  exact ⟨b, h.K_nonneg, fun _ r => (b.price_map F r).ge.trans (h.priceBound r)⟩

end OAI.NumberTheory.BSD.RADCOM.PacketRF
