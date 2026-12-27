module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorBasic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss

open CategoryTheory Limits SharedCat
open scoped MonoidalCategory

universe u

/-- Complete rational tensor length category (P2). -/
structure TensorCat where
  carrier : Type u
  [cat : SmallCategory carrier]
  [ab : Abelian carrier]
  [lin : Linear ℚ carrier]
  [mon : MonoidalCategory carrier]
  [sym : SymmetricCategory carrier]
  [len : Length carrier]
  [complete : Length.Complete carrier]
  [mul : Length.Multiplicative carrier]
  [exactTensor : TensorExact carrier]

namespace TensorCat

instance : CoeSort TensorCat (Type u) := ⟨carrier⟩
attribute [instance] cat ab lin mon sym len complete mul exactTensor

abbrev of (C : Type u) [SmallCategory C] [Abelian C] [Linear ℚ C]
    [MonoidalCategory C] [SymmetricCategory C] [Length C]
    [Length.Complete C] [Length.Multiplicative C] [TensorExact C] :
    TensorCat := ⟨C⟩

end TensorCat

/-- Length-preserving exact symmetric monoidal functor. -/
structure TensorEmb (C D : Type u)
    [SmallCategory C] [Abelian C] [Length C] [MonoidalCategory C] [SymmetricCategory C]
    [SmallCategory D] [Abelian D] [Length D] [MonoidalCategory D] [SymmetricCategory D] where
  F : C ⥤ D
  [lim : PreservesFiniteLimits F]
  [colim : PreservesFiniteColimits F]
  [braided : F.Braided]
  len_obj (X : C) : len (F.obj X) = len X

namespace TensorEmb

attribute [instance] lim colim braided

variable {C D E : Type u}
variable [SmallCategory C] [Abelian C] [Length C] [MonoidalCategory C] [SymmetricCategory C]
variable [SmallCategory D] [Abelian D] [Length D] [MonoidalCategory D] [SymmetricCategory D]
variable [SmallCategory E] [Abelian E] [Length E] [MonoidalCategory E] [SymmetricCategory E]

def refl (C : Type u) [SmallCategory C] [Abelian C] [Length C] [MonoidalCategory C] [SymmetricCategory C] :
    TensorEmb C C where
  F := 𝟭 C
  len_obj _ := rfl

def trans (L : TensorEmb C D) (R : TensorEmb D E) : TensorEmb C E where
  F := L.F ⋙ R.F
  lim := comp_preservesFiniteLimits _ _
  colim := comp_preservesFiniteColimits _ _
  len_obj X := (R.len_obj _).trans (L.len_obj X)

end TensorEmb

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Gauss
