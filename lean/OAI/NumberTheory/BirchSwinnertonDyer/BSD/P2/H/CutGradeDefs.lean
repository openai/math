module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.GradeDefs

/-!
# Grades of rational cuts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory CategoryTheory

variable {A : Arith} {X : A.C}

/-- Grade `U/L`, for rational cuts with `L ≤ U`. -/
abbrev cutGrade (L U : Cut X) : A.C := (sat L).grade (sat U)

/-- From grade cuts to cuts in `[L,U]`. -/
def cutGradeOut (L U : Cut X) (Q : Cut (cutGrade L U)) : Cut X :=
  pullCut (sat L).proj (pushCut ((sat L).gradeι (sat U)) Q)

/-- From cuts in `[L,U]` to grade cuts.
On general cuts add `L` then meet with `U`. -/
def cutGradeIn (L U P : Cut X) : Cut (cutGrade L U) :=
  pullCut ((sat L).gradeι (sat U)) (pushCut (sat L).proj P)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
