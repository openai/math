module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic

/-!
# Sums over places
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Place

open Filter Function

variable {K : Type} [Field K] [NumberField K] [Places K]

theorem injective_finite : Function.Injective (finite : FPlace K → _) :=
  fun _ _ => Place.finite.inj

theorem injective_infinite : Function.Injective (infinite : IPlace K → _) :=
  fun _ _ => Place.infinite.inj

theorem eventually_cofinite_iff {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔ ∀ᶠ v in cofinite, P (.finite v) := by
  constructor
  · exact fun h => injective_finite.tendsto_cofinite.eventually h
  rw [eventually_cofinite, eventually_cofinite]
  intro h
  refine ((h.image finite).union (Set.finite_range infinite)).subset ?_
  rintro (v | v) hv
  · exact Or.inl ⟨v, hv, rfl⟩
  · exact Or.inr ⟨v, rfl⟩

theorem map_finite_cofinite : map (finite : FPlace K → _) cofinite = cofinite :=
  Filter.ext fun _ => eventually_cofinite_iff.symm

variable {M : Type*}

@[to_additive]
theorem hasFiniteMulSupport_iff [One M] (f : Place K → M) :
    f.HasFiniteMulSupport ↔ (fun v => f (.finite v)).HasFiniteMulSupport :=
  eventually_cofinite_iff (P := fun v => f v = 1)

@[to_additive]
theorem finprod_split [CommMonoid M] (f : Place K → M) (hf : f.HasFiniteMulSupport) :
    ∏ᶠ v, f v = (∏ᶠ v, f (.finite v)) * ∏ᶠ v, f (.infinite v) := by
  have hd : Disjoint (Set.range (finite (K := K))) (Set.range infinite) := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, rfl⟩ ⟨_, h⟩
    cases h
  have hu : Set.univ = Set.range (finite (K := K)) ∪ Set.range infinite := by
    apply Set.Subset.antisymm _ (Set.subset_univ _)
    rintro (v | v) -
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr ⟨v, rfl⟩
  rw [← finprod_mem_univ, hu, finprod_mem_union' hd (hf.subset Set.inter_subset_right)
    (hf.subset Set.inter_subset_right), finprod_mem_range injective_finite,
    finprod_mem_range injective_infinite]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Place
