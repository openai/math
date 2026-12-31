module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.GateOps
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Clearing
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.Battery
import OAI.NumberTheory.Langlands.AcReassociation

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP

/-! Square compatibility of active graphs across a gate. -/

@[expose] section

open WireSys
open scoped Ac
variable {K A B : Ac.{0}} [Tensor K] [Tensor A] [Tensor B]
  [Abel A] [Measured A] [TensorMeasured A]
  [Abel B] [Measured B] [TensorMeasured B]
  {Ω S T : Store.{0}} {D : ChartBook Ω}

structure Socket (k : PackOn D K) (x : Case K A S) where
  amp : (ofCategory A).Amplifier (k.after x.wire) x.w.sys
  core : x.wire.wireSys.Amplifier k x.sys
  close (t : D.Chart) {X : K} (p : Sb (x.wire (k.bat t ⊗ₒ X))) :
    core.close t p = amp.close t ((x.wire.mul ..).inv.push p)

variable {k : PackOn D K} {x : Case K A S} {y : Case K B T}

theorem Socket.full (P : Socket k x) (h : P.amp.Full) : P.core.Full := by
  intro X p
  obtain ⟨t,u,e⟩ := h (X := x.wire X) p
  refine ⟨t,(x.wire.mul (k.bat t) X).hom.push u, ?_⟩
  erw [P.close, ← Mor.seq_push, IsoA.hom_inv,Mor.aid_push]
  exact e

theorem exists_socket [Reamp.{0}]
    (a : (ofCategory A).Amplifier (k.after x.wire) x.w.sys) :
    ∃ P : Socket k x, P.amp = a := by
  refine ⟨⟨a,a.pull (shuttle k x.wire),fun t X p => ?_⟩,rfl⟩
  refine ((a.pull_spec _).close t p).trans ?_
  change a.close t (((x.wire.mul _ _).inv ≫ₐ aid _ ⊗ₐ aid _).push p) = _
  simp

/-- Representation after following the gate and aligning the passive core wires. -/
def Pass (g : Gate x.w y.w) (i : TI (x.wire.seq g.j) y.wire)
    {X Y} (f : x.stock.arr X Y) (f' : y.stock.arr X Y) : Prop :=
  g.map f ≫ₐ y.w.F.map (i.app Y).hom = y.w.F.map (i.app X).hom ≫ₐ f'

omit [Abel A] [Measured A] [TensorMeasured A] [Abel B] [Measured B] [TensorMeasured B] in
theorem exists_pass (g : Gate x.w y.w) (i : TI (x.wire.seq g.j) y.wire)
    {X Y} (f : x.stock.arr X Y) : ∃ f', Pass g i f f' := by
  refine ⟨y.w.F.map (i.app X).inv ≫ₐ g.map f ≫ₐ y.w.F.map (i.app Y).hom, ?_⟩
  unfold Pass
  rw [← Mor.seq_assoc, ← y.w.F.map_seq, IsoA.hom_inv,y.w.F.map_aid,Mor.aid_seq]

structure Relay (P : Socket k x) (Q : Socket k y) (g : Gate x.w y.w)
    (e : x.wire.wireSys.Emb y.wire.wireSys) where
  iso : TI (x.wire.seq g.j) y.wire
  emb : x.sys.Emb y.sys
  close (t) {X} (p : x.wire.wireSys.pred (k.bat t ⊗ₒ X)) :
    emb (P.core.close t p) = Q.core.close t (e p)
  graph {X Y} (f : x.stock.arr X Y) (f' : y.stock.arr X Y) :
    Pass g iso f f' → emb (x.graph f) = y.graph f'

namespace Relay
variable {P : Socket k x} {Q : Socket k y} {g : Gate x.w y.w}
    {e : x.wire.wireSys.Emb y.wire.wireSys} (r : Relay P Q g e)

variable {C : Ac.{0}} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
    {U : Store.{0}} {z : Case K C U} {R : Socket k z}
    {h : Gate y.w z.w} {b : y.wire.wireSys.Emb z.wire.wireSys}

def seq (s : Relay Q R h b) : Relay P R (g.seq h) (b.comp e) where
  iso := ((r.iso.post h.j).trans s.iso).copyEnds (TFun.seq_assoc ..) rfl
  emb := s.emb.comp r.emb
  close t {_} p := by
    change s.emb (r.emb _) = _
    rw [r.close, s.close]
    rfl
  graph {X Y} f f'' u := by
    obtain ⟨f',v⟩ := exists_pass g r.iso f
    change s.emb (r.emb _) = _
    rw [r.graph f f' v]
    apply s.graph
    unfold Pass at v ⊢
    change h.map (g.map f) ≫ₐ z.w.F.map (h.j.map (r.iso.app Y).hom ≫ₐ (s.iso.app Y).hom) =
      z.w.F.map (h.j.map (r.iso.app X).hom ≫ₐ (s.iso.app X).hom) ≫ₐ f'' at u
    rw [z.w.F.map_seq,z.w.F.map_seq,Mor.seq_assoc, ← Mor.seq_assoc,
        ← h.passive, ← h.map_seq,v,h.map_seq,h.passive,Mor.seq_assoc] at u
    exact (z.w.F.iso (h.j.iso (r.iso.app X))).hom_epic.cancel.mp u

theorem graph_unit (f : Shelf x.w) :
    r.emb (x.graph (x.atUnit f)) = y.graph (y.atUnit (g.send f)) := by
  apply r.graph
  unfold Pass
  apply (y.w.F.iso (x.wire.seq g.j).unit).hom_epic.cancel.mp
  change y.w.F.map (x.wire.seq g.j).unit.hom ≫ₐ _ =
    y.w.F.map (x.wire.seq g.j).unit.hom ≫ₐ _
  rw [← raₐ% y.w.F.map_seq _ (r.iso.app _).hom, r.iso.unit]
  unfold Case.atUnit
  change y.w.F.map (g.j.unit.hom ≫ₐ g.j.map x.wire.unit.hom) ≫ₐ _ = _
  rw [← Mor.seq_assoc _ (y.w.F.map y.wire.unit.inv), ← y.w.F.map_seq,
      IsoA.hom_inv,y.w.F.map_aid,Mor.aid_seq]
  rw [y.w.F.map_seq,Mor.seq_assoc,g.map_seq,g.passive,Mor.seq_assoc,
      ← raₐ% y.w.F.map_seq _ (g.j.map x.wire.unit.inv), ← g.j.map_seq,IsoA.hom_inv,g.j.map_aid,y.w.F.map_aid,Mor.aid_seq,
      g.map_seq,Mor.seq_assoc,g.passive, ← raₐ% g.send_unit, ← y.w.F.map_seq,
      ← y.w.F.map_seq, ← Mor.seq_assoc g.j.unit.hom]
  exact congrArg (fun t => g.send f ≫ₐ y.w.F.map t) r.iso.unit

end Relay
end
end OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP
