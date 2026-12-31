module

public import OAI.NumberTheory.Langlands.OfCategoryRank
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.RankPP.Ranked

/-!
# Completeness on subobject systems
-/

public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

universe u
variable {C D : Ac.{u}} [Abel C] [Measured C] [LengthComplete C]

instance : (RankPP.ofCategory C).Complete where
  completeSpace X := inferInstanceAs (CompleteSpace (Sb X))

instance (F : AF D C) : F.rankPP.Complete where
  completeSpace X := inferInstanceAs (CompleteSpace (Sb (F X)))

end OAI.CategoryTheory.Langlands
