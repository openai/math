module

public import OAI.NumberTheory.BSD.C12.Spine.Payload
public import OAI.NumberTheory.BSD.Central.Arith.Ext
public import OAI.NumberTheory.BSD.C08.Replace.Setting
public import OAI.NumberTheory.BSD.C12.Diag.Screen
public import OAI.NumberTheory.BSD.Cat.Neutral.Strong
public import OAI.NumberTheory.BSD.Central.Arith.Tests

/-!
# Reconfiguring after alignment

The alignment milestone has an arithmetic system carrying payload,
and a screen where the alignment takes place. Before renewal we want
to instantiate it after passing to the limit. Use the diagonal arithmetic
extension and persist the payload. We need probe and rotation compatibility
here; no need to compare the two payloads' packets here.

`OnK` is a minor repackaging trick so that the enriched system on the
limit has definitionally the same scalars as already given.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

namespace C12

structure OnK {A : AC} [A.Tensor] (k : A.KLin Kalg) where
  base : A.Arithmetic
  eq : base.k = k

namespace OnK

variable {A : AC} [A.Tensor] {k : A.KLin Kalg}

/-- Update to definitionally equal scalars. -/
@[implicit_reducible]
def arith (q : OnK k) : A.Arithmetic :=
  { q.base with
    k
    map_scalar := fun X r => (q.base.map_scalar X r).trans
      (congrArg (fun k' : A.KLin Kalg => k'.G.map (q.base.coord.obj X).fiber r) q.eq) }

@[implicit_reducible]
def sys [A.Ambient] [A.Ntensor] [A.Scalable] (q : OnK k) : ArithSys := q.arith.sys

end OnK

open RankCircuits.EC

variable {S : ArithSys} {E : Geo} {G : PhaseGroup} {I : Type}

structure Configuration [RFClosed] {p : C07.Payload S E G} {h : p.r.IsLawful}
    (s : (p.deck h).Screen I) extends OnK s.k where
  ext : S.Ext toOnK.sys
  q : C07.Payload toOnK.sys E G
  setting : ReSetting p.r q.r ext.F s.tr
  probe : p.probes.Link ext.F.N q.probes
  rich : p.r.Rich
  rich' : q.r.Rich
  lawful : q.r.IsLawful
  tests : toOnK.sys.Tests

class Configure [RFClosed] : Prop where
  get {S : ArithSys} {E : Geo} {G : PhaseGroup} {I : Type}
    {p : C07.Payload S E G} {h : p.r.IsLawful}
    (s : (p.deck h).Screen I) (ht : S.Tests) :
    Nonempty (Configuration s)

end C12
end OAI.NumberTheory.BSD
