module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs
public import Mathlib.Basic.ENNReal.Basic

/-!
# Extended lengths
-/

@[expose] public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory Limits
open scoped ENNReal

/-- The standard faithful extended length on a category.
For categories where length is always finite prefer `Length`.
No default instance `Length → LengthInf` to avoid diamonds. -/
class LengthInf (C : Type u) [Category.{v} C] [Abelian C] where
  /-- Length data. -/
  chosen : Len C ℝ≥0∞
  faithful : chosen.Faithful

/-- The standard extended length as a `Len`. -/
abbrev LengthInf.std (C : Type u) [Category.{v} C] [Abelian C] [LengthInf C] : Len C ℝ≥0∞ :=
  LengthInf.chosen

variable {C : Type u} [Category.{v} C] [Abelian C] [LengthInf C] {X Y : C}

/-- Standard extended length. For a subobject, use `esize`. -/
def elen (X : C) : ℝ≥0∞ := LengthInf.std C X

/-- Standard extended length of a subobject. -/
def esize (S : Subobject X) : ℝ≥0∞ := (LengthInf.std C).size S

/-- Rank for the standard extended length. -/
def erk (f : X ⟶ Y) : ℝ≥0∞ := (LengthInf.std C).rk f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
