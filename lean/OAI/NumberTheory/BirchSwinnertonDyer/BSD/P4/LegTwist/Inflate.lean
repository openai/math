module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist.Map
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Twist.Local

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist

open P2 SharedCat

variable {I J P S L : Type*}
    [AddCommGroup P] [PartialOrder P] [AddCommGroup S] [PartialOrder S] [SeamFlip S]
    [AddCommGroup L] [PartialOrder L]

def extendHom (e : I ↪ J) : LegTwist I P S L →+o LegTwist J P S L :=
  mkHom (Twist.extendHom e) (piExtend e)

@[simp] theorem extendHom_apply (e : I ↪ J) (d : LegTwist I P S L) :
    extendHom e d = d.extend e := rfl

theorem inflate_add (r : P) (e : I ↪ J) (d d' : LegTwist I P S L) :
    inflate r e (d + d') = inflate r e d + d'.extend e :=
  LegTwist.ext (Twist.inflate_add ..) (map_add (piExtend e) d.leg d'.leg)

/-- Passive-axis inflation. -/
def inflateTMap (r : P) (e : I ↪ J) : TMap (LegTwist I P S L) (LegTwist J P S L) where
  toFun := inflate r e
  lin := extendHom e
  add := inflate_add r e

@[simp] theorem inflateTMap_apply (r : P) (e : I ↪ J) (d : LegTwist I P S L) :
    inflateTMap r e d = inflate r e d := rfl

@[simp] theorem inflateTMap_lin (r : P) (e : I ↪ J) :
    (inflateTMap (S := S) (L := L) r e).lin = extendHom e := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.LegTwist
