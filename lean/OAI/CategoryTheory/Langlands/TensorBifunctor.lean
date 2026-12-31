module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import OAI.NumberTheory.Langlands.BiAF

/-!
# Tensor as a bifunctor
-/

@[expose] public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

@[instance_reducible] def tensorBi (C : Ac) [SemTensor C] : BiAF C C C :=
  ⟨tObj, tMap, tMap_aid, tMap_seq, add_tMap, tMap_add⟩

end OAI.CategoryTheory.Langlands
