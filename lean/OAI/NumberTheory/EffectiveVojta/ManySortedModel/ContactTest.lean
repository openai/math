module

public import OAI.NumberTheory.EffectiveVojta.ContactCosts
public import OAI.NumberTheory.EffectiveVojta.Quotation
public import OAI.NumberTheory.EffectiveVojta.FiniteTuples

/-!
# Contact reading symbol
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u}

def contactReading (M : ManySortedModel C) {F : Fam C} [∀ c, Field (F c)] [∀ c, NumberField (F c)]
    (d : M.ty (.quote ContactCode)) (β : M.ty F) (xs : M.ty F.list) (h : M.R) : Prop :=
  M.fn (.quote ContactCode ⟶ₛ F ⟶ₛ F.list ⟶ₛ .real ⟶ₛ .prop)
    (tag% "Geo.Contact.reading") (fun _ => ContactReading) d β xs h

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
