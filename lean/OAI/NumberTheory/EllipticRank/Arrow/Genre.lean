module
public import OAI.NumberTheory.EllipticRank.Arrow.Chime
public import OAI.NumberTheory.EllipticRank.Arrow.Refrain
public import OAI.NumberTheory.EllipticRank.FQ.Wire

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ.Input
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
set_option synthInstance.maxSize 4096

open HX Obj
set_option allowUnsafeReducibility true
attribute [local reducible] Knobs.prod Input.pair Input.pairShape Input.reg

variable (z : Input) {C : HX z.G z.sig} {V : C.Obj}

@[internal] def Genre (a : z.Reg) : NSA.Obj.{0} := ★[a := a.val](Lyric a)

/-- Chime as lyric. -/
@[internal] def tune (L : Chime V) : z.Genre V.wire :=
  ★[ua := L.ua, ub := L.ub, uc := L.uc, ac := L.ac,
    x := L.x, a := L.a, b := L.b, c := L.c, d := L.d](
    ({ ua, ub, uc, ac, x, a, b, c, d } : Lyric _))

abbrev choir (a) :=
  let d := z.pair a a
  let r := z.pair d d
  z.pair r (z.pair r r)

abbrev bell (a) :=
  let d := z.pair a a
  z.pair (z.pair d d) d

@[internal] def chord {a} (l : z.Genre a) : z.Map (z.choir a) (z.bell a) := ★(l.chord)

theorem tune_chord (L : Chime V) :
    L.matrix = z.chord (z.tune L) := by
  cases L
  standardize
  rfl

end OAI.NumberTheory.EllipticRank.FQ.Input
