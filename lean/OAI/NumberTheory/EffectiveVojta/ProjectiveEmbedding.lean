module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Vector
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs

/-!
# Homogeneous contact data

This option specifies a projective embedding, homogeneous equations for
the support of the divisor and a finite set of excluded places.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.EffectiveVojta

variable {K : Type} [Field K] {X : Scheme.{0}}

/-- A specified embedding in projective space over `K`, with the
variables numbered 0 through `n-1`. The underlying
`PSpace` over ℤ and product convention match
`OAI.NumberTheory.Vojta.Projective`.
-/
structure ProjectiveEmbedding (π : X ⟶ Sp K) where
  ι : Type
  n : ℕ
  index : Fin n ≃ ι
  j : X ⟶ PSpace ι
  closed : IsClosedImmersion (prod.lift π j)

namespace ProjectiveEmbedding

variable {π : X ⟶ Sp K} (e : ProjectiveEmbedding π)

/-- Homogeneous coordinates of a point of `X` in this embedding.
Uses the standard basic opens and ratios of coordinates;
see `PSpace.Rep`. -/
def Rep {R : Type} [CommRing R] (x : X.pt R) (u : Fin e.n → R) : Prop :=
  PSpace.Rep (e.j.pt x) (u ∘ e.index.symm)

/-- The equations are homogeneous and cut out `D` as a **set**
in `X`. Tested on field-valued points (equivalently on residue
fields), using the structure hom to evaluate coefficients. -/
def Cuts (D : Set X) (B : List (MvPolynomial (Fin e.n) K)) : Prop :=
  (∀ p ∈ B, ∃ d, p.IsHomogeneous d) ∧
    ∀ {F : Type} [Field F] (x : X.pt F) (u : Fin e.n → F), e.Rep x u →
      (x.support ∈ D ↔ ∀ p ∈ B, p.eval₂ (π.pt x).toRingHom u = 0)

end ProjectiveEmbedding

/-- The geometric inputs for the homogeneous test. -/
structure HomogContact [NumberField K] (π : X ⟶ Sp K) (D : Set X) where
  S : Finset (FinPlace K)
  embedding : ProjectiveEmbedding π
  equations : List (MvPolynomial (Fin embedding.n) K)
  cuts : embedding.Cuts D equations

namespace HomogContact

variable {F : Type} [Field F] {ι : Type}

section

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- Locally primitive vector. -/
def Primitive (v : Valuation F Γ) (u : ι → F) : Prop :=
  (∀ i, v (u i) ≤ 1) ∧ ∃ i, v (u i) = 1

/-- `a` scales `p` (mapped to `F`) to a locally primitive equation. -/
def PrimitiveScale (v : Valuation F Γ) (r : K →+* F)
    (p : MvPolynomial ι K) (a : F) : Prop :=
  Primitive v (fun m => a * r (p.coeff m))

end

variable [NumberField K] [NumberField F] {π : X ⟶ Sp K} {D : Set X}

/-- Hit at a finite place: above a nonexcluded place and every nonzero
equation vanishes on reduction. In multiplicative valuation notation
the latter says: at locally primitive point coordinates, the evaluation
of each locally primitive equation has value strictly below one.

We write this existentially for the choices of primitive vectors;
the choices always exist and do not affect vanishing. -/
def hit (c : HomogContact π D) (x : X.pt F) (w : FinPlace F) : Prop :=
  let r := (π.pt x).toRingHom
  let v := w.valuation F
  w.comap r ∉ c.S ∧ ∃ u, c.embedding.Rep x u ∧ Primitive v u ∧
    ∀ p ∈ c.equations, p ≠ 0 → ∃ a, PrimitiveScale v r p a ∧ v (a * p.eval₂ r u) < 1

end HomogContact

end OAI.NumberTheory.EffectiveVojta
