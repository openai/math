module
public import OAI.NumberTheory.BirchSwinnertonDyer.CoeffBasic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.PrimImpl.PrimaryImpl

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P4

/-- Eligibility as primary coefficient system for our alphabet.
Based on split 1-motives and stamps; see PrimaryImpl, kept behind
a private import to limit exposure. -/
def Coeff.IsPrimary (_A : Coeff) : Prop := by
  exact Coeff.PrimImpl.IsPrimary _A

/-- The full subcategory of primary systems. -/
abbrev Primary := ObjectProperty.FullSubcategory (C := Coeff) Coeff.IsPrimary

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
