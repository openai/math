module

public import Mathlib.GroupTheory.Index

/-!
# Finite index range

Helper instances for induction along homomorphisms.
-/

public section

namespace OAI.GroupTheory.Langlands

variable {G H B : Type*} [Group G] [Group H] [Group B]

scoped instance (S : Subgroup G) [S.FiniteIndex] : S.subtype.range.FiniteIndex := by
  rw [S.range_subtype]
  infer_instance

theorem finiteIndex_range_of_surjective {f : H →* G} (hf : Function.Surjective f) :
    f.range.FiniteIndex := by
  rw [f.range_eq_top_of_surjective hf]
  infer_instance

scoped instance : (MonoidHom.id G).range.FiniteIndex :=
  finiteIndex_range_of_surjective fun g => ⟨g, rfl⟩

scoped instance (e : H ≃* G) : (e : H →* G).range.FiniteIndex :=
  finiteIndex_range_of_surjective e.surjective

scoped instance (f : H →* G) (g : G →* B) [f.range.FiniteIndex] [g.range.FiniteIndex] :
    (g.comp f).range.FiniteIndex := by
  constructor
  rw [← MonoidHom.map_range, Subgroup.index_map]
  have : (f.range ⊔ g.ker).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
  exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero

end OAI.GroupTheory.Langlands
