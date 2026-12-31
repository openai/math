module

public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Geom
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Strata

/-!
# Points in finite closed subsets
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false

open CategoryTheory NumberTheory.Langlands.AG Space

variable {X Y : Spc}

lemma closed_section {i : Y ⟶ X} {f : X ⟶ Y}
    (hf : Separated f) (e : i ≫ f = 𝟙 Y) : ClosedImm i :=
  ClosedImm.of_comp (by rw [e]; exact .of_isIso _) hf

lemma lft_immersion {i : Y ⟶ X} (h : Immersion i) : LocallyFiniteType i := by
  obtain ⟨_,_,_,hc,ho,rfl⟩ := h
  exact hc.finiteMap.finiteType.locallyFiniteType.comp
    (ho.locally _)

variable {K : Type} [Field K] [IsAlgClosed K] {f : X ⟶ spec K}

lemma has_rational (hf : LocallyFiniteType f) (hne : Nonempty X.Pt) :
    ∃ s, s ≫ f = 𝟙 _ := by
  obtain ⟨x⟩ := hne
  exact hf.exists_lift_geom _ (ptMap f x) ⟨x,by simp⟩

lemma finite_closed_rational (hf : LocallyFiniteType f) (sep : Separated f)
    {Z : Set X.Pt} (hZ : IsClosed Z) (fin : Z.Finite)
    (x) (hx : x ∈ Z) :
    ∃ s, s ≫ f = 𝟙 _ ∧ x ∈ Set.range (ptMap s) := by
  have := hf.locNoetherian
  let W := {y | y ∈ Z ∧ ∃ s, s ≫ f = 𝟙 _ ∧ y ∈ Set.range (ptMap s)}
  have ws : W.Finite := fin.subset (fun _ h => h.1)
  have cw : IsClosed W := by
    rw [← Set.biUnion_of_singleton W]
    apply ws.isClosed_biUnion
    rintro _ ⟨_,s,e,t,rfl⟩
    have : Subsingleton (spec K).Pt := (ptSpec _).injective.subsingleton
    convert (closed_section sep e).pt.isClosed_range using 1
    exact Set.Subset.antisymm (Set.singleton_subset_iff.mpr ⟨_,rfl⟩)
      (by rintro _ ⟨z,rfl⟩; rw [Subsingleton.elim z t]; simp)
  obtain ⟨A,_,_,i,hi,rfl⟩ := immersion_through x
  by_contra h
  obtain ⟨B,_,_,j,hj,k⟩ := shrink_test (A := A)
    ((cw.isOpen_compl.preimage (continuous_ptMap i)).mem_nhds
      (fun w => h w.2))
  obtain ⟨s,e⟩ := has_rational
    ((show LocallyFiniteType j from hj.locally _).comp ((lft_immersion hi).comp hf)) inferInstance
  let t := origin (CommAlgCat.of ℤ K)
  refine k (Set.mem_range_self (ptMap s t)) ⟨?_,s ≫ j ≫ i,
    by simpa only [Category.assoc], t, by simp⟩
  exact ((origin_generic A).mem_closed_set_iff (hZ.preimage (continuous_ptMap i))).mp hx
    (Set.mem_univ _)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
