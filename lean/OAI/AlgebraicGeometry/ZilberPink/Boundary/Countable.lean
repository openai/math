module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Avoidance

/-!
# Countable intersections of constructible sets

Nonempty via the finite intersection property.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.NumberTheory.Transcendence Set

open TopologicalSpace
attribute [local instance high] zar

variable {X : Type} [Var X] {ι : Type*} [Nonempty ι]

lemma exists_min_zcl (a : ι → Set X) :
    ∃ i, ∀ j, a j ⊆ a i → zcl (a j) = zcl (a i) := by
  let f (i) : Closeds X := ⟨zcl (a i),zc_zcl⟩
  obtain ⟨_,⟨i,rfl⟩,h⟩ := wellFounded_lt.has_min _ (range_nonempty f)
  exact ⟨i,fun j hj => (zcl_mono hj).eq_of_not_ssubset (h _ (mem_range_self j))⟩

lemma exists_forall_mem_zk [Countable ι] (a : ι → Set X)
    (ha : ∀ i, ZK (a i)) (hne : ∀ i, (a i).Nonempty) (hd : Directed (· ⊇ ·) a) :
    ∃ x, ∀ i, x ∈ a i := by
  obtain ⟨i,hi⟩ := exists_min_zcl a
  obtain ⟨x,hx⟩ := hne i
  obtain ⟨t,ht,-⟩ := exists_mem_comp (subset_zcl hx)
  refine exists_mem_of_mem_sch ht.zi.eta ha (fun l => ?_)
  obtain ⟨j,hj,hl⟩ := hd i l
  obtain ⟨u,hu,rfl⟩ := comp_zcl_iff.mp ((hi j hj).symm ▸ ht : Comp (zcl (a j)) t)
  rw [hu.zi.eta_zcl]
  exact (sch_subset_sch (hu.zk (ha j)) (ha l)).mpr (hu.subset.trans hl)
    (hu.zi.eta_mem_sch (hu.zk (ha j)))

end OAI.AlgebraicGeometry.ZilberPink.AG
