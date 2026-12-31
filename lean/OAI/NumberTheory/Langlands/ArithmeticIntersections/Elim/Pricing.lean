module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Symbols
public import OAI.NumberTheory.Langlands.WireSys.WireBasic
public import OAI.NumberTheory.Langlands.RawPP.PPOps
public import OAI.NumberTheory.Langlands.RankedDegree

/-!
# Priced predicates

Core setting for the conditioning and tensor-category construction in
Paper I (and cf. Paper II on seeds). A predicate system with tensor
operations, and degree functions. We may have several symbols (with
degrees) over the same wire.

We start with systems where neither intersections nor degrees behave
multiplicatively. We shall pass to subsystems with that good behavior.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

variable {C : Ac} [Tensor C]

/-- Ranked predicate system with tensor operations and degrees. -/
structure Pricing (S : Symbols C) (W : WireSys C) where
  /-- Degree functions. -/
  degree {A : C} (x : S.sym A) : Degree (W.pred A)
  /-- Different symbols on the same wire have the same rational cuts. -/
  same_rat {A : C} (x y : S.sym A) (p : W.pred A) :
    degree x p ≠ ⊥ → degree y p ≠ ⊥
  /-- Direct sums. -/
  degree_prod {A B : C} (x : S.sym A) (y : S.sym B) (p : W.pred A)
      (q : W.pred B) :
    degree (S.sum x y) (W.prod p q) = degree x p + degree y q
  /-- Symbols matched by isomorphisms. -/
  degree_match {A B : C} {x : S.sym A} {y : S.sym B} {e : IsoA A B}
      (h : S.Match e x y) (p : W.pred A) :
    degree y (W.map e.hom p) = degree x p
  /-- Cylinder degree lower bound (only rational cuts needed). -/
  le_cyl {A B : C} (x : S.sym A) (y : S.sym B) (p : W.pred A)
      (h : degree x p ≠ ⊥) :
    degree x p * ↑(W.mass B) + degree y ⊤ * ↑(rk p) ≤
      degree (S.tensor x y) (W.ten.cyl B p)

namespace Pricing

variable {W : WireSys C} {S : Symbols C} (P : Pricing S W) {A : C}

/-- Rational = finite degree, independent of label. -/
def Rational (p : W.pred A) : Prop := P.degree (S.base _) p ≠ ⊥

theorem rational_iff (x : S.sym A) (p : W.pred A) :
    P.Rational p ↔ P.degree x p ≠ ⊥ :=
  ⟨P.same_rat _ _ _, P.same_rat _ _ _⟩

theorem Rational.ne_bot {P : Pricing S W} {p : W.pred A} (h : P.Rational p)
    (x : S.sym A) : P.degree x p ≠ ⊥ :=
  (P.rational_iff ..).1 h

/-- Density of rational predicates. -/
def DenseRat : Prop := ∀ A : C, Dense {p : W.pred A | P.Rational p}

end Pricing

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
