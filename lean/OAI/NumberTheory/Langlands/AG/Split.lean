module

public import OAI.NumberTheory.Langlands.AG.Partition
public import OAI.NumberTheory.Langlands.AG.Geom
public import OAI.NumberTheory.Langlands.AG.SmoothDefs

import OAI.NumberTheory.Langlands.AG.MorphismsRed
import OAI.NumberTheory.Langlands.AG.UnramDiag
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Splitting étale spaces over algebraically closed fields -/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space

variable {k : Type} [CommRing k] {X : Space k}
variable {K : Type} [Field K] [Algebra k K] [IsAlgClosed K]
variable {f : X ⟶ Spec (CommAlgCat.of k K)}

public lemma section_of_nonempty (h : LocallyFiniteType f) (hne : Nonempty X.Pt) :
    ∃ s, s ≫ f = 𝟙 _ :=
  h.exists_lift_geom (𝟙 _) (ptMap f hne.some) (by rw [ptMap_id]; exact ⟨_,rfl⟩)

public lemma split_unramified (hu : FormallyUnramified f) (hf : FiniteType f) :
    ∃ (n : ℕ) (s : Fin n → (Spec (CommAlgCat.of k K) ⟶ X)),
      OpenPartition s ∧ ∀ i, s i ≫ f = 𝟙 _ := by
  have := hf.representable.scheme
  have := (hf.quasiCompact.isQuasiCompact (IsAffine.spec _).isQuasiCompact).compact
  let S := Spec (CommAlgCat.of k K)
  have : Subsingleton S.Pt := (ptSpec _).injective.subsingleton
  let p : S.Pt := (ptSpec _).symm ⊥
  have ho {s : S ⟶ X} (e : s ≫ f = 𝟙 _) : OpenImm s :=
    Diag.cancel OpenImm (e.symm ▸ CompStable.id _)
      ((formallyUnramified_iff_diag hf.locallyFiniteType).mp hu)
  have h (x : X.Pt) : ∃ s : S ⟶ X, s ≫ f = 𝟙 _ ∧ ptMap s p = x := by
    let i := (X.red (closure {x})).ι
    have hi : ClosedImm i := closedImm_red isClosed_closure
    obtain ⟨z,_⟩ := (range_red (closure {x})).ge (subset_closure rfl : x ∈ closure {x})
    obtain ⟨s,e⟩ := section_of_nonempty
      (hi.finiteMap.proper.finiteType.comp hf).locallyFiniteType ⟨z⟩
    rw [← Category.assoc] at e
    have hc : ptMap (s ≫ i) p ∈ closure {x} := by
      rw [ptMap_comp]; exact (range_red _).le ⟨_,rfl⟩
    obtain ⟨_,⟨q,rfl⟩,he⟩ := mem_closure_iff.mp hc _ (ho e).isOpen ⟨p,rfl⟩
    exact ⟨_,e, (Subsingleton.elim q p) ▸ he⟩
  choose s hs es using h
  have tr (x : X.Pt) (q) : ptMap (s x) q = x := Subsingleton.elim p q ▸ es x
  have : DiscreteTopology X.Pt := discreteTopology_iff_isOpen_singleton.mpr fun x => by
    have r : Set.range (ptMap (s x)) = {x} := le_antisymm
      (by rintro _ ⟨q,rfl⟩; exact tr x q)
      (Set.singleton_subset_iff.mpr ⟨p,es x⟩)
    exact r ▸ (ho (hs x)).isOpen
  have : Finite X.Pt := finite_of_compact_of_discrete
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin X.Pt
  exact ⟨n,s ∘ e.symm,
    ⟨fun _ => ho (hs _), fun x => ⟨e x,p,by simp [tr]⟩,
      fun h => e.symm.injective (by simpa [tr] using h)⟩,
    fun _ => hs _⟩

end OAI.NumberTheory.Langlands.AG
