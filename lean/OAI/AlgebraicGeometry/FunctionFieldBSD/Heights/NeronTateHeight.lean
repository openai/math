module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Base
public import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Defs
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.IsDual

/-!
## The Néron–Tate height

For mutually dual abelian varieties A,D with Poincaré line P.
We specify the height by the degree formula: extend P to a line
bundle on the product of the connected models (the fiberwise identity
components of the Néron models), normalized so it is trivial at zero.
For sections of the connected models, the height pairing is the degree
of this line pulled back to the base. Extend to all rational points
by biadditivity. Equivalently, the same characterization quantifying over
all smooth models with connected fibers — this is the form below.

Degree here is *absolute*, measuring a closed point v by
`log_p #κ(v)`. Thus this is the rational height to be multiplied by `log p`
for the real pairing in the BSD formula. We use P (not its inverse);
the opposite sign convention gives the same regulator.
-/

@[expose] public section
noncomputable section

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

/-- Absolute degree of a line bundle on the base curve. -/
def Base.absDeg (B : Base) (L : B.X.Pic) : ℤ :=
  B.deg * L.degree B.π

/-- h is the rational Néron–Tate pairing. -/
def IsHeight (B : Base) (A D : AGp (Sp B.K)) (P : A.Bi D)
    (h : A.ratPt →+ D.ratPt →+ ℚ) : Prop :=
  ∀ (G H : AGp B.X), G.Good → H.Good →
  ∀ (a : AGp.Cart B.η.hom A G) (d : AGp.Cart B.η.hom D H)
    (L : G.Bi H),
    -- L extends P and is trivial at the origin.
    (a.prod d).alg.hom.picMap L = P →
    (G.prod H).zeroHom.hom.picMap L = 0 →
  ∀ (x : A.ratPt) (y : D.ratPt)
    (z : B.X ⟶ (G.prod H).alg.X),
    -- z is a section extending (x,y).
    z ≫ (G.prod H).alg.π = 𝟙 B.X →
    B.η.hom ≫ z = (AGp.pairPt x y).val.hom ≫ (a.prod d).alg.hom →
    h x y = (B.absDeg (z.picMap L) : ℚ)

end OAI.AlgebraicGeometry.FunctionFieldBSD
