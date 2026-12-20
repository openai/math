module

public import OAI.NumberTheory.BSD.RADCOM.C11.GVal.Grade
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Power
public import OAI.NumberTheory.BSD.RADCOM.C11.Score.Column
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Probe

/-!
# Coupled centerings

Relation between the two centerings from the grade label.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C11

variable {C : Sheet} [C.Length] [C.Ranked] [C.Tensor] [C.Reg]
variable {β : Beta} {W : C.Ob}

structure CoupledPlane (S : Finset TBin) (cen unc : Plane β W)
    (L : Label W.End GVal) : Prop where
  grade : GradeLabel β S L.law
  integral {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (q x) :
    (L.power I).Integral (cen.probe q x) (W.word I).oneCol
  shifted {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
      (q x) (A : (W.word I).Col) :
    ((L.power I).column A).Shifted ((cen.probe q x).D A) ((unc.probe q x).D A)
      (fun y => quadM (GVal.wordG y) x)

end OAI.NumberTheory.BSD.RADCOM.C11
