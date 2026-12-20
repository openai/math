module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Standard
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Typed
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.FunctorsLinear
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total
import OAI.NumberTheory.BSD.RADCOM.Cat.Pullback.Map
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

/-!
# Transporting wall systems

Here the functor is total. For covers, triangle, etc., assume PP as well.
For example tensoring by an object in our usual setting can be handled
by applying the lemmas to `x.tensorLeft`.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

open Sheet

variable {C C' : Sheet} (F : C.Map C')
variable {J : Type} {W W' : WallRep C J} {f : HMat ℕ → C.Arr}
variable {D : WallDom}
variable {T : Tower} {m m' : MarkMap T C} {P : HMat ℕ → Prop}

namespace WallRep

theorem Typed.map (h : W.Typed D) : (W.map F).Typed D where
  on ha hp := F.arr_on (h.on ha hp)

theorem MarkTyped.map (h : W.MarkTyped D P m) :
    (W.map F).MarkTyped D P (m.map F) where
  on ha hv hu := F.arr_on (h.on ha hv hu)

theorem Agree.map (h : W.Agree D W') : (W.map F).Agree D (W'.map F) where
  X ha := congrArg F.ob (h.X ha)
  d ha hp := congrArg F.arr (h.d ha hp)

end WallRep

theorem MarkMap.Agree.map (h : m.Agree D P m') :
    (m.map F).Agree D P (m'.map F) :=
  fun _ _ _ ha hv hu => congrArg F.arr (h ha hv hu)

variable [F.Total]

private theorem comp {a b : C.Arr} {x y z}
    (ha : a :ₒ x ⟶ y) (hb : b :ₒ y ⟶ z) :
    F.arr (b ⊚ a) = F.arr b ⊚ F.arr a :=
  F.arr_compT (ha.tgt.trans hb.src.symm)

private theorem square {a b c d : C.Arr} {x y z v w}
    (ha : a :ₒ x ⟶ y) (hb : b :ₒ y ⟶ z)
    (hc : c :ₒ x ⟶ v) (hd : d :ₒ v ⟶ w)
    (h : b ⊚ a = d ⊚ c) :
    F.arr b ⊚ F.arr a = F.arr d ⊚ F.arr c := by
  rw [← comp F ha hb, ← comp F hc hd, h]

namespace WallRep

theorem Laws.map (h : W.Laws D) (dc : D.Closed) : (W.map F).Laws D where
  on := (h.typed.map F).on
  zero ha hp hp0 := (congrArg F.arr (h.zero ha hp hp0)).trans (F.arr_idT _)
  add ha hp hq he := (congrArg F.arr (h.add ha hp hq he)).trans
    (comp F (h.on ha hp) (h.on (dc.step ha hp) hq))
  comm ha hp hq := square F
    (h.on ha hp) (h.on (dc.step ha hp) hq)
    (h.on ha hq) (h.on (dc.step ha hq) hp)
    (h.comm ha hp hq)

theorem Hom.map (h : W.Hom D W' f) (dc : D.Closed)
    (hw : W.Typed D) (hw' : W'.Typed D) :
    (W.map F).Hom D (W'.map F) (fun A => F.arr (f A)) where
  on ha := F.arr_on (h.on ha)
  comm ha hp := square F (hw.on ha hp) (h.on (dc.step ha hp))
    (h.on ha) (hw'.on ha hp) (h.comm ha hp)

theorem Iso.map (h : W.Iso D W' f) (dc : D.Closed)
    (hw : W.Typed D) (hw' : W'.Typed D) :
    (W.map F).Iso D (W'.map F) (fun A => F.arr (f A)) where
  toHom := h.toHom.map F dc hw hw'
  iso ha := F.iso_arrT (h.iso ha)

theorem MarkLaws.map (h : W.MarkLaws D P m) (dc : D.Closed)
    (pc : D.MarkClosed P) (hw : W.Typed D) :
    (W.map F).MarkLaws D P (m.map F) where
  on := (h.typed.map F).on
  one ha := (congrArg F.arr (h.one ha)).trans (F.arr_idT _)
  add ha hv hs ht := (congrArg F.arr (h.add ha hv hs ht)).trans
    (F.arr_addT ((h.on ha hv hs).par (h.on ha hv ht)))
  mul ha hv hk hs ht := (congrArg F.arr (h.mul ha hv hk hs ht)).trans
    (comp F (h.on ha hv hs) (h.on (pc.valid ha hv) hk ht))
  comm ha hv hs hp := square F (hw.on ha hp) (h.on (dc.step ha hp) hv hs)
    (h.on ha hv hs) (hw.on (pc.valid ha hv) hp) (h.comm ha hv hs hp)

theorem MarkLinear.map [C.Linear KB] [C'.Linear KB] [F.Linear KB]
    (h : W.MarkLinear D m) : (W.map F).MarkLinear D (m.map F) := by
  intro A ha a
  rw [MarkMap.map_apply, h ha, map_X]
  exact Map.Linear.sca _ (F.dom_all _) _

theorem Inverts.map {p : Wall J} (h : W.Inverts D p) : (W.map F).Inverts D p :=
  fun _ ha => F.iso_arrT (h ha)

theorem Kills.map {p : Wall J} (h : W.Kills D p) : (W.map F).Kills D p where
  zero ha := (congrArg F.arr (h.zero ha)).trans (F.arr_zeroT _ _)
  alt hq he := (h.alt hq he).map F

theorem Stabilize.map {r : Wall J} (h : W.Stabilize D r W' f) (dc : D.Closed)
    (hw : W.Typed D) (hw' : W'.Typed D) :
    (W.map F).Stabilize D r (W'.map F) (fun A => F.arr (f A)) where
  toHom := h.toHom.map F dc hw hw'
  inverts := h.inverts.map F
  iso ha := (h.iso ha).mono fun _ hn => F.iso_arrT hn

end WallRep

theorem MarkMap.Intertwine.map (h : m.Intertwine D P m' f)
    (pc : D.MarkClosed P)
    (hm : W.MarkTyped D P m) (hm' : W'.MarkTyped D P m')
    (hf : ∀ ⦃A⦄, D.Valid A → f A :ₒ W.X A ⟶ W'.X A) :
    (m.map F).Intertwine D P (m'.map F) (fun A => F.arr (f A)) :=
  fun _ _ _ ha hv hs => square F (hm.on ha hv hs) (hf (pc.valid ha hv))
    (hf ha) (hm'.on ha hv hs) (h ha hv hs)

theorem WallRep.Lex.map [F.MidExact] (h : W.Lex D) : (W.map F).Lex D :=
  fun _ _ _ ha hp hq he => (h ha hp hq he).map F

theorem MarkMap.Lex.map [F.MidExact] (h : m.Lex D P) : (m.map F).Lex D P :=
  fun _ _ _ _ ha hv hs hp => (h ha hv hs hp).map F

variable [F.PP]

private theorem full_ne_of (x : C.Ob) (h : (F.ob x).full ≠ ⊥) : x.full ≠ ⊥ :=
  fun e => h (by rw [← F.cut_fullT, e, F.cut_bot])

namespace WallRep

theorem map_im (W : WallRep C J) (p : Wall J) (A) :
    (W.map F).im p A = F.cut (W.im p A) :=
  (F.cut_imT _).symm

theorem Cover.map (h : W.Cover D) : (W.map F).Cover D := by
  intro A p q ha hp hq he hn
  rw [map_d, map_d, ← F.cut_imT, ← F.cut_imT, ← F.cut_sup,
    h ha hp hq he (full_ne_of F _ hn), F.cut_fullT, map_X]

theorem MarkCover.map (h : W.MarkCover D P m) :
    (W.map F).MarkCover D P (m.map F) := by
  intro A H s t ha hv hs hp hn
  rw [MarkMap.map_apply, MarkMap.map_apply, ← F.cut_imT, ← F.cut_imT, ← F.cut_sup,
    h ha hv hs hp (full_ne_of F _ hn), F.cut_fullT, map_X]

theorem TriangleAt.map {W : WallRep C ℤ} {i j A} (h : W.TriangleAt i j A) :
    (W.map F).TriangleAt i j A := by
  intro k t hr ht ht'
  rw [map_im, map_im, map_im, ← F.cut_sup]
  exact F.cut_mono (h k hr ht ht')

theorem Triangle.map {W : WallRep C ℤ} {s} (h : W.Triangle s) :
    (W.map F).Triangle s :=
  fun _ _ hi hj hij => (h hi hj hij).map F

theorem Freeze.map {p : Wall J} (h : W.Freeze D p W' f) (dc : D.Closed)
    (hw : W.Typed D) (hw' : W'.Typed D) :
    (W.map F).Freeze D p (W'.map F) (fun A => F.arr (f A)) where
  toHom := h.toHom.map F dc hw hw'
  kills := h.kills.map F
  ker ha := by rw [← F.cut_kerT, h.ker ha, map_im]
  epi ha := (h.epi ha).mono fun _ hn => F.epi_arrT hn


variable [C.Length] [C'.Length]

theorem IsStd.map_scale {s rw c} (h : W.IsStd s rw c) {r : ℝ}
    (hr : ∀ X, (F.ob X).rk = r * X.rk) :
    (W.map F).IsStd s rw (r * c) where
  laws := h.laws.map F (WallDom.axes_closed ..)
  cover := h.cover.map F
  rk ha := by rw [map_X, hr, h.rk ha, mul_assoc]

theorem IsStd.map [F.LengthPreserving] {s rw c} (h : W.IsStd s rw c) :
    (W.map F).IsStd s rw c where
  laws := h.laws.map F (WallDom.axes_closed ..)
  cover := h.cover.map F
  rk ha := by rw [map_X, F.rk_ob (F.dom_all _), h.rk ha]

end WallRep
end OAI.NumberTheory.BSD.RADCOM
