module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorBasic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Coherent arithmetic categories
-/

@[expose] public section

noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.P2.H

open BSD.SharedCat
open scoped Classical

namespace ArithAux

variable {C G : Type u} [SmallCategory C] [SmallCategory G] (η : C ⥤ G)

def bundle (X : C) : Prop :=
  ∀ S : Subobject X, IsZero (η.obj S) → IsZero (S : C)

def neutral (deg : C → ℝ) (X : C) : Prop :=
  bundle η X ∧ deg X = 0 ∧ ∀ S : Subobject X, deg S ≤ 0

end ArithAux

open ArithAux in
structure Arith where
  C : Type u
  G : Type u

  [iSmallCategoryC : SmallCategory C]
  [iAbelianC : Abelian C]
  [iLinearC : Linear ℚ C]
  [iMonoidalCategoryC : MonoidalCategory C]
  [iSymmetricCategoryC : SymmetricCategory C]
  [iSmallCategoryG : SmallCategory G]
  [iAbelianG : Abelian G]
  [iLinearG : Linear ℚ G]
  [iMonoidalCategoryG : MonoidalCategory G]
  [iSymmetricCategoryG : SymmetricCategory G]
  [iLengthG : Length G]
  [iLengthCompleteG : Length.Complete G]
  [iLengthMultiplicativeG : Length.Multiplicative G]

  η : C ⥤ G
  [iBraided : η.Braided]
  [iηLim : PreservesFiniteLimits η]
  [iηColim : PreservesFiniteColimits η]

  [iTensorC : TensorRightExact C]
  [iTensorG : TensorExact G]

  degFn : C → ℝ
  deg_shortExact {s : ShortComplex C} (h : s.ShortExact) :
    degFn s.X₂ = degFn s.X₁ + degFn s.X₃
  deg_pos_torsion (X : C) (h : IsZero (η.obj X)) (hne : ¬ IsZero X) : 0 < degFn X

  largest_torsion (X : C) :
    ∃ T, IsGreatest {S : Subobject X | IsZero (η.obj S)} T
  bundle_cover (X : C) :
    ∃ (B : C) (_ : bundle η B) (f : B ⟶ X), Epi f
  tensor_bundle (X Y : C) : bundle η X → bundle η Y → bundle η (X ⊗ Y)
  bundle_left (X : C) : bundle η X → PreservesFiniteLimits (tensorLeft X)
  bundle_right (X : C) : bundle η X → PreservesFiniteLimits (tensorRight X)
  deg_tensor (X Y : C) (h : bundle η X) :
    degFn (X ⊗ Y) = len (η.obj X) * degFn Y + degFn X * len (η.obj Y)

  deg_bounded (X : C) (h : bundle η X) : ∃ r, ∀ S : Subobject X, degFn S ≤ r
  degree_usc (X : C) (h : bundle η X) (r : ℝ) :
    IsClosed {S : Subobject (η.obj X) |
      ∃ T : Subobject X, T.fmap η = S ∧ r ≤ degFn T}

  tensor_neutral (X Y : C) :
    neutral η degFn X → neutral η degFn Y → neutral η degFn (X ⊗ Y)
  neutral_unit : neutral η degFn (𝟙_ C)

  torsionSize (X : C) (h : IsZero (η.obj X)) :
    IsSize (fun S : Subobject X => degFn S)

namespace Arith
attribute [instance] iSmallCategoryC
attribute [instance] iAbelianC
attribute [instance] iLinearC
attribute [instance] iMonoidalCategoryC
attribute [instance] iSymmetricCategoryC
attribute [instance] iSmallCategoryG
attribute [instance] iAbelianG
attribute [instance] iLinearG
attribute [instance] iMonoidalCategoryG
attribute [instance] iSymmetricCategoryG
attribute [instance] iLengthG
attribute [instance] iLengthCompleteG
attribute [instance] iLengthMultiplicativeG
attribute [instance] iBraided iηLim iηColim
attribute [instance] iTensorC iTensorG
end Arith

variable {A : Arith.{u}}

/-- Rank in C. -/
def mass (X : A.C) : ℝ := len (A.η.obj X)

/-- Degree in C. -/
def deg (X : A.C) : ℝ := A.degFn X

/-- Torsion object. -/
class Torsion (X : A.C) : Prop where
  generic_zero : IsZero (A.η.obj X)

/-- A bundle has no nonzero torsion subobject. -/
class Bundle (X : A.C) : Prop where
  isZero_of_sub_torsion : ∀ S : Subobject X, IsZero (A.η.obj S) → IsZero (S : A.C)

/-- Semistable bundle of slope zero; includes zero. -/
class Neutral (X : A.C) : Prop extends Bundle X where
  deg_zero : deg X = 0
  deg_sub : ∀ S : Subobject X, deg (S : A.C) ≤ 0

instance (X : A.C) [h : Torsion X] : MetricSpace (Subobject X) :=
  (A.torsionSize X h.generic_zero).metricSpace

instance (X : A.C) [h : Torsion X] : LengthLattice (Subobject X) :=
  (A.torsionSize X h.generic_zero).lengthLattice

/-- A cut in X means a subobject of its generic fiber. -/
abbrev Cut (X : A.C) := Subobject (A.η.obj X)

variable {X Y : A.C}

/-- Generic cut represented by a subobject. -/
abbrev liftCut (S : Subobject X) : Cut X := S.fmap A.η

/-- A cut is rational if it has an integral representative. -/
def Rational (S : Cut X) : Prop := ∃ T : Subobject X, liftCut T = S

/-- Subobject is saturated when quotient is a bundle. -/
def Saturated (S : Subobject X) : Prop := Bundle (S.quot)

/-- Saturated representative, for rational cuts. -/
def sat (S : Cut X) : Subobject X :=
  if h : ∃ T : Subobject X, liftCut T = S ∧ Saturated T then h.choose else ⊥

/-- Real degree, for rational cuts. -/
def cutDeg (S : Cut X) : ℝ := deg (sat S : A.C)

/-- Cut degree with value -∞ on irrational cuts. -/
def cutDegree (S : Cut X) : WithBot ℝ := if Rational S then ↑(cutDeg S) else ⊥

/-- A cut is clear if rational of degree zero. -/
structure Clear (S : Cut X) : Prop where
  rational : Rational S
  cutDeg_zero : cutDeg S = 0

/-- External product of cuts. -/
def tensorCut (S : Cut X) (T : Cut Y) : Cut (X ⊗ Y) :=
  imageSubobject ((S.arrow ⊗ₘ T.arrow) ≫ (Functor.Monoidal.μIso A.η _ _).hom)

scoped infixr:70 " ⊗ₖ " => tensorCut

instance (X : A.C) [h : Bundle X] : TensorFlat X :=
  ⟨A.bundle_left X h.isZero_of_sub_torsion, A.bundle_right X h.isZero_of_sub_torsion⟩

instance [hx : Bundle X] [hy : Bundle Y] : Bundle (X ⊗ Y) :=
  ⟨A.tensor_bundle X Y hx.isZero_of_sub_torsion hy.isZero_of_sub_torsion⟩

theorem bundle_iff : Bundle X ↔ ArithAux.bundle A.η X :=
  ⟨fun h => h.isZero_of_sub_torsion, fun h => ⟨h⟩⟩

theorem neutral_iff : Neutral X ↔ ArithAux.neutral A.η deg X :=
  ⟨fun h => ⟨bundle_iff.mp h.toBundle, h.deg_zero, h.deg_sub⟩,
    fun h => @Neutral.mk _ _ (bundle_iff.mpr h.1) h.2.1 h.2.2⟩

instance : Neutral (𝟙_ A.C) := neutral_iff.mpr A.neutral_unit

instance [hx : Neutral X] [hy : Neutral Y] : Neutral (X ⊗ Y) :=
  neutral_iff.mpr (A.tensor_neutral X Y (neutral_iff.mp hx) (neutral_iff.mp hy))
/-- Left factor cylinder. -/
def cylL (S : Cut X) (Y : A.C) : Cut (X ⊗ Y) := S ⊗ₖ ⊤

/-- Right factor cylinder. -/
def cylR (X : A.C) (T : Cut Y) : Cut (X ⊗ Y) := ⊤ ⊗ₖ T

/-- Pushforward along the generic fiber of an arrow. -/
abbrev pushCut (f : X ⟶ Y) (S : Cut X) : Cut Y := S.push (A.η.map f)

/-- Pullback along the generic fiber of an arrow. -/
abbrev pullCut (f : X ⟶ Y) (S : Cut Y) : Cut X := S.pull (A.η.map f)

end BSD.P2.H

end OAI.NumberTheory.BirchSwinnertonDyer
