module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MirrorSeq
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Limit
import OAI.NumberTheory.Langlands.OpExact
import OAI.NumberTheory.Langlands.EquivExact
import OAI.NumberTheory.Langlands.AbelOp
import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.SeqRank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree

/-!
# Constructing a conjugate ALim: functors
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirroring

variable {I : Type} {U : UFrame I} {R R' : I → Arith}
variable {T L T' L' : Arith} {s : Map T L} {s' : Map T' L'}
variable (p : ALim U R s) (r : ∀ i, Reversal (R' i) (R i))
variable {t : Reversal T T'} {l : Reversal L L'}
variable (c : Conjugation t l s.toTMap s'.toTMap)

open Conjugation

/-- Square with reversed target. -/
def right :
    TI (t.mirrorB.seq (T'.genT.seq s'.gT)) ((T.genT.seq s.gT).op.seq l.genericT) :=
  let u := (t.mirrorFiber.post s'.gT).copyEnds (TFun.seq_assoc ..) (TFun.seq_assoc ..)
  (u.trans (c.toTI.symm.pre T.genT.op)).copyEnds rfl (TFun.seq_assoc ..).symm

def mid :
    TI (p.b.op.seq (T.genT.seq s.gT).op) (p.closed.genT.op.seq p.g.op) :=
  oppositeTI ((p.fiber.copyEnds (TFun.seq_assoc ..) rfl).symm)

def left {h : UIClosed U R'} {k : UIClosed U R} :
    TI ((MirrorSeq.bT r h k).op.seq k.genT.op)
      (h.genT.seq (MirrorSeq.gT r).op) :=
  oppositeTI (MirrorSeq.fiber r h k).symm

/-- Sandwich reversed family, old limit, reversal. -/
@[implicit_reducible]
def revData : ALimData U R' s' where
  closed := p.closed.of_reverse r
  g := ((MirrorSeq.gT r).op.seq p.g.op).seq l.genericT
  b := ((MirrorSeq.bT r _ _).op.seq p.b.op).seq t.mirrorB
  fiber := (pasteTI (pasteTI (left r) (mid p)) (right c)).copyEnds
    (TFun.seq_assoc ..).symm rfl

theorem rev_iso {A : ∀ i, (R' i).Bundle} (u : UI U A) :
    ((revData p r c).iso u).hom =
      (c.app (p.bundle (u.reverse r)).gen).inv ≫ₐ l.g.map (p.iso (u.reverse r)).inv := by
  let Y := (p.bundle (u.reverse r)).gen
  change ((s'.g.map (aid (t.g Y)) ≫ₐ (c.app Y).inv) ≫ₐ
      l.g.map (p.g.map (aid (u.reverse r).gen) ≫ₐ (p.iso (u.reverse r)).inv)) = _
  rw [AF.map_aid, AF.map_aid, Mor.aid_seq, Mor.aid_seq]

theorem rev_exact : (revData p r c).g.toAF.Exact :=
  let g : AF (GSeq U R') (GSeq U R).op := (MirrorSeq.gT r).op.toAF
  have e : g.IsEquiv := MirrorSeq.gEquiv r
  (e.exact.seq
    (p.g.toAF.exact_op.mpr p.exact)).seq l.anti.fromOp.exact

private theorem opEso {C D : Ac} {F : AF C D} (h : F.EssSurj) : F.op.EssSurj := by
  intro Y
  obtain ⟨X, ⟨e⟩⟩ := h Y.unop
  exact ⟨X.op, ⟨e.op.symm⟩⟩

theorem rev_eso : (revData p r c).g.toAF.EssSurj :=
  ((MirrorSeq.gEquiv (U := U) r).essSurj.seq (opEso p.eso)).seq
    l.anti.fromOp.isEquiv.essSurj

theorem rev_cover : (revData p r c).b.toAF.EssSurj :=
  (((MirrorSeq.bEso r (p.closed.of_reverse r) p.closed).seq (opEso p.cover))).seq
    t.bAnti.fromOp.isEquiv.essSurj

private theorem seqCut_rev (X : GSeq U R') (V : ∀ i, Sb (X.1 i)) :
    U.seqCut (MirrorSeq.gT r X.op) (fun i => (r i).cut (V i)) =
      ((MirrorSeq.gT r).map (U.seqCut X V).incl.op).ker := by
  refine U.seqCut_ext fun i => ?_
  erw [U.sub_seqCut, (U.seqEval_exact i).sub_ker]
  have e : ((U.seqEval _ i).map (U.seqCut X V).incl).range = V i := U.sub_seqCut ..
  rw [← e]
  exact (r i).cut_range _

theorem rev_gCut (X : GSeq U R') (V : ∀ i, Sb (X.1 i)) :
    (revData p r c).gCut X V =
      l.cut (p.gCut (MirrorSeq.gT r X.op) (fun i => (r i).cut (V i))) := by
  unfold ALimData.gCut
  rw [seqCut_rev, p.exact.sub_ker, l.cut_ker]
  rfl

open Filter Topology

theorem rev_cuts (X : GSeq U R') : Function.Surjective ((revData p r c).gCut X) := by
  let Y := MirrorSeq.gT r X.op
  intro V
  obtain ⟨W, h⟩ := l.cut_surjective (P := p.g Y) V
  obtain ⟨Z, e⟩ := p.cuts Y W
  choose Z' e' using fun i => (r i).cut_surjective (P := X.1 i) (Z i)
  exact ⟨Z', (rev_gCut p r c X Z').trans ((congrArg l.cut
    ((congrArg _ (funext e')).trans e)).trans h)⟩

theorem rev_rank (X : GSeq U R') :
    Tendsto (fun i => (R' i).rank (X.1 i)) U.f (𝓝 (L'.rank ((revData p r c).g X))) := by
  let Y := MirrorSeq.gT r X.op
  change Tendsto _ _ (𝓝 (L'.rank (l.g (p.g Y))))
  rw [l.rank]
  exact (p.rank Y).congr fun i => (r i).rank (X.1 i)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mirroring
