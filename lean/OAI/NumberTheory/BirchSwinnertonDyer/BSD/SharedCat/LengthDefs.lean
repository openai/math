module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SubobjectComplete
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Monoidal.Category


@[expose] public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory Limits
open scoped MonoidalCategory

/-- Nonnegative additive length, not necessarily faithful.
Intended targets `M` include `ℝ` and `ENNReal`. -/
structure Len (C : Type u) [Category.{v} C] [Abelian C]
    (M : Type*) [AddCommMonoid M] [PartialOrder M] where
  /-- Length of an object. -/
  toFun : C → M
  zero' {X} (h : IsZero X) : toFun X = 0
  nonneg' (X) : 0 ≤ toFun X
  iso' {X Y} (e : X ≅ Y) : toFun X = toFun Y
  exact' {S : ShortComplex C} (h : S.ShortExact) :
    toFun S.X₂ = toFun S.X₁ + toFun S.X₃

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : C}
variable {M : Type*} [AddCommMonoid M] [PartialOrder M]

instance : CoeFun (Len C M) (fun _ => C → M) := ⟨Len.toFun⟩

/-- Length of a subobject. -/
def Len.size (L : Len C M) (S : Subobject X) : M := L S

/-- The rank of an arrow. We use `imageSubobject`. -/
def Len.rk (L : Len C M) (f : X ⟶ Y) : M := L.size (imageSubobject f)

/-- Zero length detects the zero object. -/
def Len.Faithful (L : Len C M) : Prop := ∀ ⦃X⦄, L X = 0 → IsZero X

/-- The standard faithful real length on a length category.

See `Length.ofLen` to construct; the cached property `isSize` need not be supplied.
-/
class Length (C : Type u) [Category.{v} C] [Abelian C] where
  /-- Length data. -/
  chosen : Len C ℝ
  faithful : chosen.Faithful
  isSize (X : C) : IsSize (chosen.size : Subobject X → ℝ)

/-- The standard length as a `Len`. -/
abbrev Length.std (C : Type u) [Category.{v} C] [Abelian C] [Length C] : Len C ℝ :=
  Length.chosen

variable [Length C]

/-- Standard length. For a subobject, use `size`. -/
def len (X : C) : ℝ := Length.std C X

/-- Rank for the standard length. -/
def rk (f : X ⟶ Y) : ℝ := (Length.std C).rk f

instance (X : C) : MetricSpace (Subobject X) :=
  (Length.isSize X).metricSpace

instance (X : C) : LengthLattice (Subobject X) :=
  (Length.isSize X).lengthLattice

/-- In particular we require length of unit = 1. No tensor-exactness hypothesis
here; add separately if needed. -/
class Length.Multiplicative (C : Type u) [Category.{v} C] [Abelian C] [Length C]
    [MonoidalCategory C] : Prop where
  len_tensor (X Y : C) : len (X ⊗ Y) = len X * len Y
  len_unit : len (𝟙_ C) = 1

/-- A length category complete in gap. See `Length.Complete.of_completeSpace`
to construct from metric completeness alone; we cache order completeness too. -/
class Length.Complete (C : Type u) [Category.{v} C] [Abelian C] [Length C] : Prop where
  completeSpace (X : C) : CompleteSpace (Subobject X)
  lubs (X : C) : ∀ s : Set (Subobject X), ∃ x, IsLUB s x

attribute [instance] Length.Complete.completeSpace

instance [Length.Complete C] : SubobjectComplete C where
  exists_isLUB := fun {X} => Length.Complete.lubs X

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
