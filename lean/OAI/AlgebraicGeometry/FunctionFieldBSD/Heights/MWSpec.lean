module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Witness
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Reg

@[expose] public section

open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

/-- Mordell–Weil and heights package. -/
class MWPackage : Prop where
  finite (B : Base) (A : AGp (Sp B.K)) (a : A.AbVar) :
    Module.Finite ℤ A.ratPt
  height (B : Base) (A D : AGp (Sp B.K)) (P : A.Bi D) (d : A.IsDual D P) :
    ∃! h, IsHeight B A D P h
  witness (B : Base) (A D : AGp (Sp B.K)) (P : A.Bi D) (d : A.IsDual D P) :
    HeightWitness B A D P
  regulator (B : Base) (A D : AGp (Sp B.K)) (P : A.Bi D) (d : A.IsDual D P)
    (h : A.ratPt →+ D.ratPt →+ ℚ) (H : IsHeight B A D P h) :
    ∃ r, IsRegulator h r ∧ 0 < r

end OAI.AlgebraicGeometry.FunctionFieldBSD
