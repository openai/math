module

public import OAI.NumberTheory.Langlands.LocalGeneric
public import OAI.NumberTheory.Langlands.SerreFractions
import OAI.NumberTheory.Langlands.GenericBasic

/-!
# Generic fibers are a localization
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FG

open scoped Ac

universe u

variable [GenericSeed.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

def Denom {A B : FB C} (f : Mor A B) : Prop := ((gen C).map f).IsIso

theorem loc (C : Ac.{u}) [Abel C] [TauDepth C] [Measured C] [LengthComplete C] :
    (GenericSeed.data C).d.RightFrac Denom where
  inverts := fun _ _ _ h => h
  roof g := gen_roof g
  cancel := by
    intro A _ f g h
    have hd : Denom (aid A) := (gen C).map_isIso (Mor.IsIso.aid _)
    exact ⟨_,_,hd, by rw [gen_faithful h]⟩

end OAI.NumberTheory.Langlands.FG
