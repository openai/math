module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Strata
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.Noetherian

/-! # Peeling off one stratum open in a given closed subset -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Set TopologicalSpace

variable {X : Spc}

private def Peelable {α : Type*} [TopologicalSpace α] (z : Set α) :=
  ∃ x ∈ z, ∃ u, IsOpen u ∧ x ∈ u ∧ z ∩ u ⊆ closure {x}

private lemma peelable_sober {α : Type*} [TopologicalSpace α]
    [NoetherianSpace α] [QuasiSober α]
    {z : Set α} (hz : IsClosed z) (ne : z.Nonempty) : Peelable z := by
  obtain ⟨x,hx⟩ := ne
  have h := irreducibleComponent_mem_irreducibleComponents (⟨x,hx⟩ : z)
  obtain ⟨o,ho,⟨y,hy⟩,t⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _ h
  obtain ⟨w,hw,rfl⟩ := ho
  obtain ⟨g,hg⟩ := QuasiSober.sober (h.1.image _ continuous_subtype_val.continuousOn)
    (hz.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ h))
  refine ⟨g,(hg.mem_closed_set_iff hz).mpr ?_,w,hw,
    (hg.mem_open_set_iff hw).mpr ⟨y.1,⟨_,t hy,rfl⟩,hy⟩,?_⟩
  · rintro _ ⟨x,_,rfl⟩; exact x.prop
  · rw [hg]; rintro v ⟨hv,e⟩; exact ⟨⟨v,hv⟩,t e,rfl⟩

variable [LocNoetherianScheme X]

private lemma peelable {z : Set X.Pt} (hz : IsClosed z) (ne : z.Nonempty) :
    Peelable z := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨A,c,hc,p,rfl⟩ := IsScheme.exists_chart x
  have := hc.isNoetherianRing
  have t := hc.point_isOpenEmbedding
  obtain ⟨g,hg,u,hu,hm,e⟩ := peelable_sober (hz.preimage t.continuous) ⟨p,hx⟩
  refine ⟨point c g,hg,_,t.isOpenMap _ hu, mem_image_of_mem _ hm,?_⟩
  rintro _ ⟨h,_,hy,rfl⟩
  rw [← image_singleton]
  exact image_closure_subset_closure_image t.continuous ⟨_, e ⟨h,hy⟩,rfl⟩

lemma Stratified.peel {P : PullPredicate X} (t : Stratified P)
    {z : Set X.Pt} (hz : IsClosed z) (ne : z.Nonempty) :
    ∃ (A : CommAlgCat.{0} ℤ) (_ : IsDomain A) (_ : IsNoetherianRing A)
      (i : Spec A ⟶ X), Immersion i ∧ P i ∧
        ∃ u, IsOpen u ∧ range (ptMap i) = z ∩ u := by
  obtain ⟨x,hx,u,hu,hm,sub⟩ := peelable hz ne
  obtain ⟨A,_,_,i,hi,rfl⟩ := immersion_through x
  obtain ⟨B,_,_,j,hj,s⟩ := shrink_test
    ((hu.preimage (continuous_ptMap i)).mem_nhds hm)
  obtain ⟨C,_,_,k,hk,g⟩ := t (j ≫ i)
  let b := k ≫ j
  have hb := hk.comp hj
  refine ⟨C, inferInstance,inferInstance,b ≫ i,hb.immersion.comp hi,g (𝟙 _),?_⟩
  obtain ⟨v,hv,ev⟩ := hi.pt.isInducing.isOpen_iff.mp hb.pt.isOpen_range
  obtain ⟨w,d,hw,hd,ed⟩ := immersion_range hi
  refine ⟨_,hu.inter (hv.inter hw),?_⟩
  rw [ptMap_comp', Set.range_comp]
  have wd a : ptMap i a ∈ w ∩ d := by rw [← ed]; exact mem_range_self _
  apply le_antisymm
  · rintro _ ⟨a,ha,rfl⟩
    have z' := ((origin_generic A).mem_closed_set_iff (hz.preimage (continuous_ptMap i))).mp hx
    refine ⟨z' (mem_univ a), s ?_, ?_,(wd _).1⟩
    · obtain ⟨c,rfl⟩ := ha
      exact ⟨_,(ptMap_comp k j c).symm⟩
    · exact ev.ge ha
  · change ptMap i ⁻¹' v = range (ptMap b) at ev
    rw [← ev,image_preimage_eq_inter_range,ed]
    rintro x ⟨h1,h2,h3,h4⟩
    exact ⟨h3,h4,closure_minimal (singleton_subset_iff.mpr (wd _).2) hd (sub ⟨h1,h2⟩)⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
