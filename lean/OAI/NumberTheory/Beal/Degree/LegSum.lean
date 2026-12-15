module

public import OAI.NumberTheory.Beal.Cone.AtSite

public section
namespace OAI.NumberTheory.Beal.Cone.Leg

variable {L : PriceModel} {X Y : Type} {ι : Type*}

theorem space_sum (s : Finset ι) (M : ι → Leg L X) :
    (∑ i ∈ s, M i).space = ∏ i ∈ s, (M i).space := by
  classical
  induction s using Finset.induction_on <;> simp [*]

theorem comap_sum (s : Finset ι) (M : ι → Leg L X) (p : Y → X) :
    (∑ i ∈ s, M i).comap p = ∑ i ∈ s, (M i).comap p :=
  map_sum (⟨⟨fun m : Leg L X => m.comap p, comap_zero _⟩,
    fun _ _ => comap_add ..⟩ : Leg L X →+ Leg L Y) M s

-- See also `BoseSlice.atSite_sum`.
theorem place_sum (s : Finset ι) (M : ι → Leg L X) (a : Plane) :
    (∑ i ∈ s, M i).atSite a = ∑ i ∈ s, (M i).atSite a :=
  map_sum (⟨⟨fun m : Leg L X => m.atSite a, atSite_zero _⟩,
    fun _ _ => atSite_add ..⟩ : Leg L X →+ Body L X) M s

theorem prod_mem_sum (s : Finset ι) {M : ι → Leg L X} {f : ι → X → L.K}
    (hf : ∀ i ∈ s, f i ∈ (M i).space) :
    ∏ i ∈ s, f i ∈ (∑ i ∈ s, M i).space := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one _
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, space_add]
    exact Submodule.mul_mem_mul (hf a (Finset.mem_insert_self ..))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

open scoped Pointwise in
theorem gen_sum {I : Type} [Fintype I] {M : I → Leg L X} {D : I → Type}
    {f : ∀ i, D i → X → L.K}
    (h : ∀ i, (M i).Gen (f i)) :
    (∑ i, M i).Gen (fun k : ∀ i, D i => ∏ i, f i (k i)) := by
  rw [Gen, space_sum]
  unfold Gen at h
  simp_rw [← h]
  rw [Submodule.prod_span]
  congr 1
  ext u
  rw [Set.mem_finsetProd]
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨fun i => f i (k i), fun _ => ⟨_,rfl⟩, rfl⟩
  · rintro ⟨g,hg,rfl⟩
    choose k hk using fun i => Set.mem_range.mp (hg (Finset.mem_univ i))
    exact ⟨k, Finset.prod_congr rfl (fun i _ => hk i)⟩

end OAI.NumberTheory.Beal.Cone.Leg
