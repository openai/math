module

public import OAI.AlgebraicGeometry.ZilberPink.Period.InternalIndices
public import OAI.AlgebraicGeometry.ZilberPink.Period.Balanced

/-!
# Connection matrices from a field point

For assigned derivations on a field K embedded additively and
multiplicatively in ★ℂ, `BaseConnection` says a family A of matrix-valued
coefficients reads out the de Rham connection at a point.
`TensorConnection` does the same on any expression. These will be integrable
connections in the settings of interest (limited instrument and
expression).
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard FormalFlags

variable [M : World] [Arith M] {K : Type} [Field K] [CharZero K]
variable (f : K →+* ★ ℂ) (X : InternalSystem)

/-- Field contains coefficients of the matrix-valued form. -/
def FormIn : Prop :=
  ∀ (a : ★(X.i)) (r c : ★(X.X.n)) (d : ★(X.i →₀ ℕ)),
    ☆((X.X.ω a r c).coeff d) ∈ Set.range f

/-- Field contains base point. -/
def PlaceIn (x : X.Place) : Prop :=
  ∀ a : ★(X.i), ☆(x a) ∈ Set.range f

/-- Directional derivative under f. -/
def DirectionData (D : Derivation ℚ K K) (x d : X.Place) : Prop :=
  ∀ a : ★(X.i), ∃ z : K, ☆(x a) = f z ∧ ☆(d a) = f (D z)

/-- Root connection readout. -/
def BaseConnection (x : X.Place) (A : Coeff K X.rank.E) : Prop :=
  ∀ (D : Derivation ℚ K K) (d : X.Place), DirectionData f X D x d →
    (A D).map f = asMat ℂ _ _ ✧(X.X.ω.atVec x d)

/-- Expression connection readout. -/
def TensorConnection (e : ★ TensorExpr) (x : X.Place) (A : Coeff K (X.track e).E) : Prop :=
  ∀ (D : Derivation ℚ K K) (d : X.Place), DirectionData f X D x d →
    (A D).map f = asMat ℂ _ _ ✧(lieAction e (X.X.ω.atVec x d))

end OAI.AlgebraicGeometry.ZilberPink.Period
