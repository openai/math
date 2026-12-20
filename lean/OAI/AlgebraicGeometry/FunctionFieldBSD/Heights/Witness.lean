module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.NeronTateHeight

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

/-- Non-vacuity of the tests in the height degree formula. -/
def HeightWitness (B : Base) (A D : AGp (Sp B.K)) (P : A.Bi D) : Prop :=
  ∃ (G H : AGp B.X) (_ : G.Good) (_ : H.Good)
    (a : AGp.Cart B.η.hom A G) (d : AGp.Cart B.η.hom D H)
    (L : G.Bi H),
    (a.prod d).alg.hom.picMap L = P ∧
    (G.prod H).zeroHom.hom.picMap L = 0 ∧
    ∀ (x : A.ratPt) (y : D.ratPt),
     ∃ (m n : ℕ) (_ : 0 < m) (_ : 0 < n) (z : B.X ⟶ (G.prod H).alg.X),
     z ≫ (G.prod H).alg.π = 𝟙 B.X ∧
     B.η.hom ≫ z = (AGp.pairPt (m • x) (n • y)).val.hom ≫ (a.prod d).alg.hom

end OAI.AlgebraicGeometry.FunctionFieldBSD
