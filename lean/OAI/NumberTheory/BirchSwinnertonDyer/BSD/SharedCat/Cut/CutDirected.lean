module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut
public import Mathlib.Order.Directed

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

scoped instance Cut.directed : IsDirectedOrder (Cut T) :=
  ⟨fun a b => ⟨a+b, le_add_of_nonneg_right b.2, le_add_of_nonneg_left a.2⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
