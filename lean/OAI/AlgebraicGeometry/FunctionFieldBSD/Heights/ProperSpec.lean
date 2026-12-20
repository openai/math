module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.NeronTateHeight

/-! Comparison with Weil heights on proper models. -/

@[expose] public section
open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence CategoryTheory

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

class ProperHeights : Prop where
  /-- There exists a proper model with the line extending. -/
  model (B : Base) (A D : AGp (Sp B.K)) (P : A.Bi D) (d : A.IsDual D P) :
    ∃ (M : Scheme.{0}) (p : M ⟶ B.X) (i : (A.prod D).alg.X ⟶ M) (L : M.Pic),
      IsProper p ∧ IsPullback i (A.prod D).alg.π p B.η.hom ∧ i.picMap L = P
  /-- Rational points extend uniquely on any proper model. -/
  extend (B : Base) {M : Scheme.{0}} (p : M ⟶ B.X) (hp : IsProper p)
    (q : Sp B.K ⟶ M) (hq : q ≫ p = B.η.hom) :
    ∃! s : B.X ⟶ M, s ≫ p = 𝟙 _ ∧ B.η.hom ≫ s = q
  /-- Model height differs from canonical height by a bounded function. -/
  bound (B : Base) (A D : AGp (Sp B.K)) (P : A.Bi D) (d : A.IsDual D P)
    (h : A.ratPt →+ D.ratPt →+ ℚ) (H : IsHeight B A D P h)
    (M : Scheme.{0}) (p : M ⟶ B.X) (hp : IsProper p) (i : (A.prod D).alg.X ⟶ M)
    (hi : IsPullback i (A.prod D).alg.π p B.η.hom) (L : M.Pic) (hL : i.picMap L = P) :
    ∃ C : ℚ, ∀ (x : A.ratPt) (y : D.ratPt) (s : B.X ⟶ M),
      s ≫ p = 𝟙 _ → B.η.hom ≫ s = (AGp.pairPt x y).val.hom ≫ i →
      |(B.absDeg (s.picMap L) : ℚ) - h x y| ≤ C

end OAI.AlgebraicGeometry.FunctionFieldBSD
