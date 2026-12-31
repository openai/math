module

public import OAI.NumberTheory.Langlands.Base.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Groups
public import OAI.NumberTheory.Langlands.PlacesRestrict
public import OAI.NumberTheory.Langlands.Place.Weight

/-!
# Regularity of designated places
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Base

/-- The designated places are coprime in each field, refine in extensions, and
have the prescribed weights (local degree divided by global degree). -/
class Regular (B : Base) : Prop where
  coprime (F : LField) : Pairwise fun v w => (B.place F v).Coprime (B.place F w)
  under {F E : LField} (h : F ≤ E) (v : Place E) :
    (B.place E v).Under (B.place F (v.restrict (LField.incl h)))
  weight (F : LField) (v : Place F) : (B.place F v).weight = v.weight

end OAI.NumberTheory.Langlands.Base
