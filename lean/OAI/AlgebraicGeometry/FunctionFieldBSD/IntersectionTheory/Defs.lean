module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pic
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler

/-!
# Degree on curves and intersection on surfaces

Defined via Euler characteristics, so meaningful on proper
schemes over a field. We make no fuss about defining the `Pic` version:
pick arbitrary representatives, everything is invariant under isomorphism.

* `L.euler f`: Euler characteristic
* `L.degree f`: degree in dimension one
* `L.inter f M`: intersection number in dimension two

Here `f : X ⟶ Sp k`, `L M : X.Line` or `X.Pic`.
-/

@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry CategoryTheory

variable {k : Type} [Field k] {X : Scheme.{0}}

namespace OAI.NumberTheory.Transcendence.LineBundle

/-- Euler characteristic of a line bundle. -/
def euler (L : X.Line) (f : X ⟶ Sp k) : ℤ :=
  L.toMod.euler f

/-- Degree of a line bundle (on a proper curve). -/
def degree (L : X.Line) (f : X ⟶ Sp k) : ℤ :=
  L.euler f - (1 : X.Line).euler f

/-- Intersection number of two line bundles (on a proper surface). -/
def inter (L : X.Line) (f : X ⟶ Sp k) (M : X.Line) : ℤ :=
  (L * M).degree f - L.degree f - M.degree f

end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry.Scheme.Pic

def euler (L : X.Pic) (f : X ⟶ Sp k) : ℤ :=
  L.rep.euler f

def degree (L : X.Pic) (f : X ⟶ Sp k) : ℤ :=
  L.rep.degree f

def inter (L : X.Pic) (f : X ⟶ Sp k) (M : X.Pic) : ℤ :=
  L.rep.inter f M.rep

end AlgebraicGeometry.Scheme.Pic
