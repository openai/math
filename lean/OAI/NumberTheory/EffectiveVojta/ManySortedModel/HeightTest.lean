module

public import OAI.NumberTheory.EffectiveVojta.HeightTest
public import OAI.NumberTheory.EffectiveVojta.Quotation
public import OAI.NumberTheory.EffectiveVojta.FiniteTuples

/-!
# Height predicate in the many-sorted language
-/

@[expose] public section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C) {F : Fam C}
variable [∀ c, Field (F c)] [∀ c, NumberField (F c)]

def heightReading
    (d : M.ty (.quote HeightCode)) (β : M.ty F) (xs : M.ty F.list) (h : M.R) : Prop :=
  M.fn (.quote HeightCode ⟶ₛ F ⟶ₛ F.list ⟶ₛ .real ⟶ₛ .prop) (tag% "HeightReading")
    (fun c => HeightReading (F := F c)) d β xs h

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
