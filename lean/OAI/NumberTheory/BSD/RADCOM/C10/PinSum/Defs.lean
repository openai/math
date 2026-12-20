module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Split

/-!
# Pin sums

A `PinSum e f` witnesses disjoint union, with arbitrary anchor and pin
types (not definitionally sum types). Applications include a decomposition
of slots into two subfamilies and the induced repeat geometry.

Contrast `PinSplit`, where only pins split, sharing anchors.

For a partition `s : Split i j` define `s.block X Y` by padding
Hermitian matrices along the embeddings. This transports covariance
to sums of pins and of contexts.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

variable {I J K : Type} [Finite I] [Finite J]

/-- Hermitian block-diagonal. -/
def Split.block {i : I ↪ K} {j : J ↪ K} (_ : Split i j)
    (X : HMat I) (Y : HMat J) : HMat K :=
  X.pull (QMat.select i) + Y.pull (QMat.select j)

/-- Rectangular block-diagonal. -/
def Split.qblock {i : I ↪ K} {j : J ↪ K} (_ : Split i j)
    {I' J' K' : Type} [Finite I'] [Finite J']
    {i' : I' ↪ K'} {j' : J' ↪ K'} (_ : Split i' j')
    (A : QMat I I') (B : QMat J J') : QMat K K' :=
  (QMat.select i).adj * A * QMat.select i' +
  (QMat.select j).adj * B * QMat.select j'

variable {P : Pins I} {Q : Pins J} {R : Pins K}

/-- Disjoint union of anchors and pins. -/
structure PinSum (e : PinEmb P R) (f : PinEmb Q R) : Prop where
  anc : Split e.anc f.anc
  pin : Split e.pin f.pin

theorem PinSum.symm {e : PinEmb P R} {f : PinEmb Q R} (h : PinSum e f) : PinSum f e :=
  ⟨h.anc.symm, h.pin.symm⟩

theorem Desk.Sum.pinSum {a b c : Desk} (s : Desk.Sum a b c) :
    PinSum s.left.toPinEmb s.right.toPinEmb :=
  ⟨s.anc, s.pin⟩

/-- Disjoint union of contexts compatible with embeddings on displays.
The displayed `PinSum` condition is separate. -/
structure Ctx.Sum [Finite K] (e : PinEmb P R) (f : PinEmb Q R)
    (a : Ctx P) (b : Ctx Q) (c : Ctx R)
    extends Desk.Sum a.toDesk b.toDesk c.toDesk where
  left_comm : a.incl.trans left.toPinEmb = e.trans c.incl
  right_comm : b.incl.trans right.toPinEmb = f.trans c.incl

end OAI.NumberTheory.BSD.RADCOM.C10
