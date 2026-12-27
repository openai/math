module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Locally trivial classes in Weierstrass coordinates

At each place the point trivializing the cocycle may have coordinates
in the algebraic closure of the completion.
-/

@[expose] public section

namespace OAI.NumberTheory.EllipticCurve.TateShafarevich

open IsDedekindDomain NumberField WeierstrassCurve.Affine
open scoped Classical NumberField

universe u

variable {k : Type u} [Field k] (E : WeierstrassCurve k)

/-- The restricted cocycle is a coboundary over `L`, for every choice of
embedding of algebraic closures. -/
def IsCoboundaryOver
    (z : Gal(AlgebraicClosure k/k) → (E.toAffine.baseChange (AlgebraicClosure k)).Point)
    (L : Type u) [Field L] [Algebra k L] : Prop :=
  ∀ j : AlgebraicClosure k →ₐ[k] AlgebraicClosure L,
    ∃ P : (E.toAffine.baseChange (AlgebraicClosure L)).Point,
      ∀ (σ : Gal(AlgebraicClosure L/L)) (τ : Gal(AlgebraicClosure k/k)),
        (∀ x, j (τ x) = σ (j x)) →
        Point.map j (z τ) = Point.map (σ.toAlgHom.restrictScalars k) P - P

/-- Continuous cocycles locally trivial at every place. -/
def IsLocallyTrivialCocycle [NumberField k]
    (z : Gal(AlgebraicClosure k/k) → (E.toAffine.baseChange (AlgebraicClosure k)).Point) : Prop :=
  IsLocallyConstant z ∧
  (∀ σ τ, z (σ * τ) = z σ + Point.map σ.toAlgHom (z τ)) ∧
  (∀ v : InfinitePlace k, IsCoboundaryOver E z v.Completion) ∧
  ∀ v : HeightOneSpectrum (𝓞 k), IsCoboundaryOver E z (v.adicCompletion k)

/-- Locally trivial Galois cocycles modulo global coboundaries. -/
def LocallyTrivialClasses [NumberField k] : Type u :=
  Quot fun z w : {z // IsLocallyTrivialCocycle E z} =>
    ∃ P : (E.toAffine.baseChange (AlgebraicClosure k)).Point,
      ∀ σ, z.val σ - w.val σ = Point.map σ.toAlgHom P - P

end OAI.NumberTheory.EllipticCurve.TateShafarevich
