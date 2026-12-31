module

public import OAI.NumberTheory.Langlands.AG.Birational
public import Mathlib.FieldTheory.Perfect

/-!
# Ordinary normalization APIs
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {f : Y ⟶ X}

/-- A space equipped with a field-valued point witnessing normality in that field.
For targets of the normalization-in-a-field construction.
-/
structure NormalIn {K : CommAlgCat.{0} k} (x : X K) : Prop where
  normal : NormalP X
  dense : DenseRange (point x)
  closed {A : CommAlgCat.{0} k} {y : X A} (hy : IsChart y)
    (φ : A ⟶ K) (he : X.map φ y = x) :
    letI := φ.hom.toRingHom.toAlgebra
    IsIntegrallyClosedIn A K

variable (k) in
/-- Existence of normalization in the field of a point. -/
class FieldNormalizationAPI : Prop where
  exists_normalIn {X : Space k} [IsScheme X] {K : CommAlgCat.{0} k}
    (hK : IsField K) (x : X K) :
    ∃ (Y : Space k) (f : Y ⟶ X), IntegralMap f ∧ ∃ y, f.app y = x ∧ NormalIn y

variable (k) in
/-- Finiteness of normalization for reduced finite type schemes over a perfect field. -/
class FiniteNormalizationAPI : Prop where
  normalization {K : Type} [Field K] [PerfectField K] [Algebra k K]
    {X : Space k} {p : X ⟶ Spec (CommAlgCat.of k K)}
    (hp : FiniteType p) (hr : Reduced X) :
    ∃ (Y : Space k) (f : Y ⟶ X), FiniteMap f ∧ IsNormalization f

alias FiniteType.normalization := FiniteNormalizationAPI.normalization

end OAI.NumberTheory.Langlands.AG
