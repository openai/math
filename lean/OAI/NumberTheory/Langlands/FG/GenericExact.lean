module

public import OAI.NumberTheory.Langlands.LocalGeneric
import OAI.NumberTheory.Langlands.GenericBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Testing exactness on strict short exact sequences
-/

public section

namespace OAI.NumberTheory.Langlands.FG

open scoped Ac

universe u

variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

theorem exact {D : Ac} [Abel D] (F : AF (FG C) D)
    (h : ∀ {A B E : FB C} {i : Mor A B} {p : Mor B E}, StrictShort i p →
      ShortExactA (F.map ((gen C).map i)) (F.map ((gen C).map p))) :
    F.Exact := by
  intro X Y Z i p k
  obtain ⟨_,_,_,_,a,b,s,e,g⟩ := gen_lift_short (B := rep Y) k
  refine (h s).of_iso (F.iso a) (.refl _) (F.iso b) ?_ ?_
  · simpa using (congrArg F.map e.symm)
  · simpa using (congrArg F.map g)

end OAI.NumberTheory.Langlands.FG
