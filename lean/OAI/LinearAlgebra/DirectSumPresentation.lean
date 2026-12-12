import Mathlib.Algebra.DirectSum.Module

/-!
A spanning independent family of linear maps gives coordinates in a direct sum.
-/

/-! ## Direct-sum partitions -/

namespace OAI.LinearAlgebra

noncomputable section

open Function

variable {I J : Type*} {K Y Z : Type*} {V : I → Type*} {W : J → Type*}
variable [Ring K] [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)]
  [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]

/-- The map from the direct sum is bijective. -/
structure DirectSumPresentation (f : ∀ i, V i →ₗ[K] Y) : Prop where
  spans (y : Y) : ∃ (s : Finset I) (x : ∀ i, V i), ∑ i ∈ s, f i (x i) = y
  independent (s : Finset I) (x : ∀ i, V i) : ∑ i ∈ s, f i (x i) = 0 → ∀ i ∈ s, x i = 0

namespace DirectSumPresentation

variable {f : ∀ i, V i →ₗ[K] Y}

section

open DirectSum
variable [DecidableEq I]

private abbrev coordinates (s : Finset I) (x : ∀ i, V i) : ⨁ i, V i :=
  ∑ i ∈ s, of V i (x i)

private lemma coordinates_map (s : Finset I) (x : ∀ i, V i) :
    toModule K I Y f (coordinates s x) = ∑ i ∈ s, f i (x i) := by
  rw [coordinates, map_sum]
  exact Finset.sum_congr rfl fun i _ => toModule_lof ..

lemma bijective (h : DirectSumPresentation f) : Bijective (toModule K I Y f) := by
  classical
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have he : coordinates x.support x = x := sum_support_of x
    rw [← he, coordinates_map] at hx
    rw [← he]
    apply Finset.sum_eq_zero
    intro i hi
    rw [h.independent _ _ hx i hi, map_zero]
  · intro y
    obtain ⟨s, x, rfl⟩ := h.spans y
    exact ⟨_, coordinates_map ..⟩

end

lemma injective (h : DirectSumPresentation f) (i : I) : Injective (f i) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let v : ∀ i, V i := update 0 i x
  have hv : v i = x := update_self ..
  exact hv ▸ h.independent {i} v (by rw [Finset.sum_singleton, hv, hx]) i (by simp)

lemma subsingleton (h : DirectSumPresentation f) (hI : IsEmpty I) : Subsingleton Y := by
  have hy (y : Y) : y = 0 := by
    obtain ⟨s, x, rfl⟩ := h.spans y
    exact Finset.sum_eq_zero (fun i => isEmptyElim i)
  exact ⟨fun a b => (hy a).trans (hy b).symm⟩

lemma post (h : DirectSumPresentation f) (r : Y →ₗ[K] Z) (hr : Bijective r)
    {g : ∀ i, V i →ₗ[K] Z} (hg : ∀ i x, r (f i x) = g i x) : DirectSumPresentation g := by
  have hs (s : Finset I) (x : ∀ i, V i) :
      r (∑ i ∈ s, f i (x i)) = ∑ i ∈ s, g i (x i) := by simp only [map_sum,hg]
  constructor
  · intro z
    obtain ⟨y, rfl⟩ := hr.2 z
    obtain ⟨s, x, rfl⟩ := h.spans y
    exact ⟨s, x, (hs s x).symm⟩
  · intro s x he
    exact h.independent _ _ (hr.1 (by rw [hs, he, map_zero]))

lemma change (h : DirectSumPresentation f) (e : J → I) (he : Bijective e)
    {g : ∀ j, W j →ₗ[K] Y} (hg : ∀ j, Injective (g j))
    (hr : ∀ j, Set.range (g j) = Set.range (f (e j))) : DirectSumPresentation g := by
  classical
  let a := Equiv.ofBijective e he
  have sums (s : Finset I) (x : ∀ i, V i) (y : ∀ j, W j)
      (r : ∀ j, g j (y j) = f (e j) (x (e j))) :
      ∑ j ∈ s.map a.symm.toEmbedding, g j (y j) = ∑ i ∈ s, f i (x i) := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl (fun i _ => (r (a.symm i)).trans
      (congrArg (fun k => f k (x k)) (a.apply_symm_apply i)))
  constructor
  · intro z
    obtain ⟨s, x, rfl⟩ := h.spans z
    have (j : J) : ∃ y, g j y = f (e j) (x (e j)) := (hr j).ge (Set.mem_range_self _)
    choose y hy using this
    exact ⟨_, y, sums s x y hy⟩
  · intro s y hy
    have (i : I) : ∃ x, f i x = g (a.symm i) (y (a.symm i)) := by
      obtain ⟨j, rfl⟩ := a.surjective i
      rw [a.symm_apply_apply]
      exact (hr j).le (Set.mem_range_self _)
    choose x hx using this
    have hxy (j : J) : f (a j) (x (a j)) = g j (y j) :=
      (hx (a j)).trans (congrArg (fun k => g k (y k)) (a.symm_apply_apply j))
    have hx0 : ∑ i ∈ s.map a.toEmbedding, f i (x i) = 0 := by
      rw [Finset.sum_map]
      exact (Finset.sum_congr rfl (fun j _ => hxy j)).trans hy
    intro j hj
    exact hg j (by
      rw [← hxy j, h.independent _ _ hx0 (a j) (Finset.mem_map.mpr ⟨j, hj, rfl⟩), map_zero, map_zero])

lemma exchange (h : DirectSumPresentation f) (e : J → I) (he : Bijective e)
    {g : ∀ j, W j →ₗ[K] Y} (q : ∀ j, W j → V (e j)) (hq : ∀ j, Bijective (q j))
    (eq : ∀ j x, f (e j) (q j x) = g j x) : DirectSumPresentation g := by
  apply h.change e he
  · exact fun j x y hxy => (hq j).1 (h.injective _ (by rw [eq, eq, hxy]))
  intro j
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, eq j x⟩
  rintro ⟨x, rfl⟩
  obtain ⟨x, rfl⟩ := (hq j).2 x
  exact ⟨_, (eq j x).symm⟩

end DirectSumPresentation

end

end OAI.LinearAlgebra
