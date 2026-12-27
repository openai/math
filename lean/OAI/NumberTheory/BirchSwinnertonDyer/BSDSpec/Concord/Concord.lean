module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Arithmetic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.StatementsAbelianIsogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Restriction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Periods.Pure
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Independence of leading coefficients over the pure period field
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Concord

open Abelian Periods CategoryTheory

/-- Leading coefficient at 1, with Euler factors, continuation
and order exactly as in strong BSD. -/
def Leading {K : Type} [Field K] [NumberField K] (A : Points K) (z : ℂ) : Prop :=
  ∃ D, IsEuler A D ∧ D.HasLeading A.rank z

/-- Simple over ℚ, via endomorphisms. -/
def Simple (B : Points ℚ) : Prop :=
  B.IsAV ∧ 𝟙 B ≠ 0 ∧ ∀ f : B ⟶ B, f ≠ 0 → f.IsIsogeny

/-- One per isogeny class among the simple varieties under consideration. -/
def Distinct {J : Type} (B : J → Points ℚ) : Prop :=
  (∀ j, Simple (B j)) ∧
    Pairwise fun j k => ¬ (B j).Isogenous (B k)

/-- One item in a list of varieties over varying fields. -/
structure Entry where
  K : Type
  [field : Field K]
  [numberField : NumberField K]
  A : Points K
  av : A.IsAV

attribute [scoped instance] Entry.field Entry.numberField

/-- Multiplicities giving a product presentation up to isogeny. -/
def Presents (x : Entry) {J : Type} (B : J → Points ℚ) (m : J → ℕ) : Prop :=
  (x.A.res ℚ).Isogenous (Points.pi fun p : Σ j, Fin (m j) => B p.1)

/-- Restrict a row to columns of positive rank. -/
def positive {J : Type} (B : J → Points ℚ) (m : J → ℕ) :
    {j // 0 < (B j).rank} → ℚ :=
  fun j => m j

structure Theorem : Prop where
  defined {K : Type} [Field K] [NumberField K] (A : Points K) :
    A.IsAV → ∃! z, Leading A z
  independent {J : Type} [Finite J] (B : J → Points ℚ) :
    Distinct B → (∀ j, 0 < (B j).rank) →
    ∀ z : J → ℂ, (∀ j, Leading (B j) (z j)) →
      AlgebraicIndependent pureField z
  /-- Even for Hom-orthogonal families. -/
  orthogonal {J : Type} [Finite J] (B : J → Points ℚ) :
    (∀ j, (B j).IsAV) → (Pairwise fun j k => Subsingleton (B j ⟶ B k)) →
    (∀ j, 0 < (B j).rank) →
    ∀ z : J → ℂ, (∀ j, Leading (B j) (z j)) →
      AlgebraicIndependent pureField z
  rank_zero (B : Points ℚ) :
    B.IsAV → B.rank = 0 → ∀ z, Leading B z → z ∈ pureField
  decompose {I : Type} [Finite I] (x : I → Entry) :
    ∃ (J : Type) (_ : Finite J) (B : J → Points ℚ) (m : I → J → ℕ),
      Distinct B ∧ ∀ i, Presents (x i) B (m i)
  factor (x : Entry) {J : Type} [Fintype J]
      (B : J → Points ℚ) (m : J → ℕ) (z : J → ℂ) :
    (∀ j, (B j).IsAV) → Presents x B m →
    (∀ j, Leading (B j) (z j)) →
      Leading x.A (∏ j, z j ^ m j)
  trdeg {I J : Type} [Finite I] [Finite J]
      (x : I → Entry) (B : J → Points ℚ) (m : I → J → ℕ) :
    Distinct B → (∀ i, Presents (x i) B (m i)) →
    ∀ z : I → ℂ, (∀ i, Leading (x i).A (z i)) →
      Algebra.trdeg pureField (IntermediateField.adjoin pureField (Set.range z)) =
        Module.rank ℚ (Submodule.span ℚ (Set.range fun i => positive B (m i)))
  elimination : Elimination

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Concord
