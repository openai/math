module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Compare
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Rind
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.LeafCheck
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.AnyGauge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Interpolate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Escape
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Spry.SprySplit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.RunProduct

/-!
# Proof of splitting

Input: an elementary cell trimming lemma (`Rind`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

open _root_.Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {S : Space} {ι α : Type} {A : Slots G ι S}

lemma Grove.Each.imp {P Q : Leaf A → Prop} {T : Grove A} (f : ∀ p, P p → Q p)
    (e : T.Each P) : T.Each Q := by
  induction T with
  | leaf p => exact f p e
  | pair _ _ i j => exact ⟨i e.1,j e.2⟩

lemma Grove.bound (T : Grove A) (h : A.Seams) :
    Bound (T.palette h) T.wires := by
  induction T with
  | leaf p => exact p.bound h
  | pair _ _ i j => exact i.product j

variable [T2Space G] (h : A.Seams)
variable (rind : Rind G)
include rind
variable {l : Filter α} {b : α → Strip G} (thin_b : Tendsto b l (thin 1))

include thin_b in
private lemma grow (T : Grove A) (c : T.Clean) (r : T.Each Readable)
    (g : Sym) (tw : Twin g T.wires) :
    ∃ M : α → Mirror (T.palette h) g T.wires, Run l M := by
  induction T with
  | leaf p =>
    change Twin g {p.P.wire} at tw
    change Readable p at r
    obtain ⟨W,U,a⟩ := exists_gauge thin_b p
    have e := r.any h thin_b tw.ne_chart a
    let s : Session h p g l b := ⟨tw,thin_b,W,U,a⟩
    exact ⟨s.mirror, s.compatible e,
      (mass_thin thin_b).congr' (s.mass.mono fun _ m => m.symm),
      s.mass.mono (fun i m => (b i).mass_pos.trans_eq m.symm),
      1/8,by norm_num,s.check (thin_b.eventually (tests rind))⟩

  | pair L R i j =>
    obtain ⟨M,m⟩ := i c.1 r.1 (tw.subset Set.subset_union_left)
    obtain ⟨N,n⟩ := j c.2.1 r.2 (tw.subset Set.subset_union_right)
    have k : Joint g L.wires R.wires := ⟨⟨(L.bound h).loc,(R.bound h).loc,c.2.2⟩,tw⟩
    exact ⟨_,m.product k n⟩

theorem splitting_of_rind {T : Grove A}
    (c : T.Clean) (r : T.Each Readable) :
    Splitting (T.palette h) ∧ Simultaneous (T.palette h) := by
  obtain ⟨g,tw⟩ := exists_twin (T.bound h).loc
  obtain ⟨M,m⟩ := grow h rind tendsto_id T c r g tw
  have spr := spry_all m.spry_one
  exact ⟨Spry.splitting spr,Spry.simultaneous spr⟩

theorem splitting_no_extra_of_rind {T : Grove A}
    (c : T.Clean) (e : T.Each (fun p => ∀ x, ¬ p.extra x)) :
    Splitting (T.palette h) ∧ Simultaneous (T.palette h) :=
  splitting_of_rind h rind c
    (e.imp (fun _ o x a => (o x a).elim))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
