module

import OAI.NumberTheory.Langlands.GraphSquare
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Relay
import OAI.NumberTheory.Langlands.WireSys.PullStrict

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-! Amplifying a square of passive wires to a gate. -/

open WireSys
open scoped Ac
variable {K A B : Ac.{0}} [Tensor K] [Tensor A] [Tensor B]
  [Abel A] [Measured A] [TensorMeasured A]
  [Abel B] [Measured B] [TensorMeasured B]
  {Ω S T : Store.{0}} {D : ChartBook Ω}
variable {k : PackOn D K} {x : Case K A Ω} {y : Case K B T}


structure Link (P : Socket k x) (Q : Socket k y) (ρ : Ω.Hom T)
    (s : WireSquare x.wire y.wire) where
  amp : (ofCategory B).Amplifier ((k.after x.wire).after s.emb) y.w.sys
  dance : amp.Dances ρ y.w.ctrl.storage
  twist (t) {Z} (p : Sb (s.emb (x.wire (k.bat t)) ⊗ₒ Z)) :
    amp.close t p = Q.amp.close t (((s.iso.app _).hom ▷ₐ Z).push p)
  shift : x.w.port.Emb (y.w.pull s.emb).port
  close (t) {Z} (p : Sb (x.wire (k.bat t) ⊗ₒ Z)) :
    shift (P.amp.close t p) = amp.close t ((s.emb.mul ..).inv.push (s.emb.sub p))
  move (m) {Z} (p : x.w.sys.pred Z) :
    shift ((x.w.ctrl.storage Z).move m p) =
      (y.w.ctrl.storage (s.emb Z)).move (ρ.move m) (shift p)

@[expose] def Link.gate {P : Socket k x} {Q : Socket k y} {ρ}
    {s : WireSquare x.wire y.wire} (l : Link P Q ρ s) : Gate x.w y.w :=
  ⟨s.emb,.ofEmb l.shift⟩

private theorem subEmb (j : TFun A B) (h : j.Scales 1) :
    ∃ e : (ofCategory A).Emb j.wireSys, ∀ {X} (p : Sb X), e p = j.sub p := by
  let s := WireSquare.post (.id A) j h
  exact ⟨(castEmb (congrArg TFun.wireSys j.id_seq)).comp
    (s.cut.comp (castEmb (pull_id _).symm)),
    fun {_} p => WireSquare.post_cut_apply (m := .id A) j h p⟩

theorem link [Reamp.{0}] {P : Socket k x} {Q : Socket k y} {ρ : Ω.Hom T}
    (full : P.amp.Full)
    (d : P.amp.Dances (.id Ω) x.w.ctrl.storage)
    (d' : Q.amp.Dances ρ y.w.ctrl.storage)
    (s : WireSquare x.wire y.wire) : Nonempty (Link P Q ρ s) := by
  obtain ⟨h,a,t⟩ := adjust (twist k s.iso.symm) d'
  obtain ⟨e,b⟩ := subEmb s.emb s.scales
  let c := shuttle (k.after x.wire) s.emb
  let v := h.pull c
  refine ⟨⟨h,a,fun i _ p => t i p,full.liftEmb v e,fun i Z p => ?_,fun m Z p => ?_⟩⟩
  · refine (Amplifier.liftEmb_close ..).trans (((h.pull_spec c).close i _).trans ?_)
    erw [b]
    change h.close i (((s.emb.mul ..).inv ≫ₐ aid _ ⊗ₐ aid _).push _) = _
    simp
  · exact Amplifier.liftSpec_move full e.spec d ((h.pull_spec c).dances a) m p

omit [Measured B] [TensorMeasured B] in
private theorem mul_inv {m n : TFun K B} (i : TI m n) (X Y) :
    (i.app (X ⊗ₒ Y)).hom ≫ₐ (n.mul ..).inv =
      (m.mul X Y).inv ≫ₐ (i.app X).hom ⊗ₐ (i.app Y).hom := by
  apply (m.mul X Y).hom_epic.cancel.mp
  rw [← Mor.seq_assoc, i.mul, Mor.seq_assoc,IsoA.hom_inv,Mor.seq_aid,
    ← Mor.seq_assoc,IsoA.hom_inv,Mor.aid_seq]

namespace Link
variable {P : Socket k x} {Q : Socket k y} {ρ} {s : WireSquare x.wire y.wire}
  (l : Link P Q ρ s) (h : P.core.Full)

private theorem core {X} (p : x.sys.pred X) :
    h.liftEmb Q.core s.cut p = (y.w.F.map (s.iso.app X).hom).push (l.shift p) := by
  obtain ⟨t,u,rfl⟩ := h p
  erw [Amplifier.liftEmb_close,P.close,Q.close,l.close,l.twist]
  refine Eq.trans ?_ (Q.amp.close_map t (s.iso.app X).hom _)
  refine congrArg (Q.amp.close t) ?_
  erw [WireSquare.cut_apply,s.scales.exact.sub_push]
  change _ = (y.wire (k.bat t) ◁ₐ (s.iso.app X).hom).push _
  erw [← Mor.seq_push, ← Mor.seq_push, ← Mor.seq_push, ← Mor.seq_push]
  erw [mul_inv,tMap_seq_tMap,Mor.seq_aid,Mor.aid_seq, ← Mor.seq_assoc (s.emb.map _)]
  rfl

omit [Abel A] [Measured A] [TensorMeasured A] in
private theorem graph {z : Stock A S} (e : x.w.port.Emb z.port)
    {X Y} (f : x.stock.arr X Y) :
    e (x.graph f) = (z.pull x.wire).F.graphSb (X := X) (Y := Y) (e.map f) := by
  rw [Case.graph,AF.graphSb_as_ker,AF.graphSb_as_ker, ← Mor.pull_bot, ← Mor.pull_bot]
  refine (e.pull ..).trans ?_
  have add {X Y} (f g : x.w.arr X Y) : e.map (f+g) = e.map f + e.map g :=
    e.hom.mapWire_add _ _
  change (e.map ((x.w.F.map _ ≫ₐ f) - x.w.F.map _)).pull (e.sb ⊥) =
    Mor.pull ((z.F.map _ ≫ₐ e.map f) - z.F.map _) ⊥
  rw [sub_eq_add_neg, sub_eq_add_neg, ← x.w.F.map_neg,add,e.map_seq,e.map_map,e.map_map,z.F.map_neg]
  exact congrArg _ e.app_bot

include h

theorem relay : Nonempty (Relay P Q l.gate s.cut) := by
  refine ⟨⟨s.iso,h.liftEmb Q.core s.cut,fun t _ p => Amplifier.liftEmb_close ..,
    fun {X Y} f f' u => ?_⟩⟩
  rw [l.core, graph]
  let i := s.iso.toAI.post y.w.F
  exact i.hom.graphSb_eq (X := X) (Y := Y) _ _ (i.app X).hom_epic (Eq.symm u)

end Link
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
