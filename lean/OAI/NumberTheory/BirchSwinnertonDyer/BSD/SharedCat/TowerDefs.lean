module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped ENNReal

universe v u

/-- Sequential continuity in joins and meets; we derive arbitrary directed versions. -/
class LengthInf.Continuous (C : Type u) [Category.{v} C] [Abelian C]
    [SubobjectComplete C] [LengthInf C] : Prop where
  esize_mono {X : C} {s : ℕ → Subobject X} (h : Monotone s) :
    esize (⨆ i, s i) = ⨆ i, esize (s i)
  elen_quot_anti {X : C} {s : ℕ → Subobject X} (h : Antitone s) :
    elen (⨅ i, s i).quot = ⨆ i, elen (s i).quot

/-- Repleteness: lifting along countable towers with epic transitions. -/
class Replete (C : Type u) [Category.{v} C] [HasLimitsOfShape ℕᵒᵖ C] : Prop where
  epi_π {F : ℕᵒᵖ ⥤ C}
    (h : ∀ n, Epi (F.map (homOfLE (Nat.le_succ n)).op)) (i : ℕᵒᵖ) : Epi (limit.π F i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
