module

public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import OAI.NumberTheory.Langlands.AG.IntegralChart
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Constructible
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.Immersion
import OAI.NumberTheory.Langlands.AG.Noetherian

/-!
# A pointwise criterion for stratification

For a locally Noetherian scheme, a pull predicate holds stratified iff through each
point there is an immersion along which the predicate holds universally.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false
open CategoryTheory NumberTheory.Langlands.AG Space

variable {X Y : Spc} {A : CommAlgCat.{0} ℤ}

/-- Generic point of an integral affine scheme. -/
def origin (A : CommAlgCat.{0} ℤ) [IsDomain A] : (Spec A).Pt :=
  (ptSpec A).symm ⊥

lemma origin_generic (A : CommAlgCat.{0} ℤ) [IsDomain A] :
    IsGenericPoint (origin A) Set.univ := by
  have h : IsGenericPoint (⊥ : PrimeSpectrum A) Set.univ :=
    (PrimeSpectrum.closure_singleton _).trans PrimeSpectrum.zeroLocus_bot
  simpa [origin] using h.image (ptSpec A).symm.continuous

lemma origin_mem [IsDomain A] {s : Set (Spec A).Pt}
    (hs : IsOpen s) (hne : s.Nonempty) : origin A ∈ s :=
  ((origin_generic _).mem_open_set_iff hs).mpr (by rwa [Set.univ_inter])

lemma immersion_range {f : Y ⟶ X} (hf : Immersion f) :
    IsLocallyClosed (Set.range (ptMap f)) := by
  obtain ⟨_,i,j,hi,hj,rfl⟩ := hf
  obtain ⟨s,hs,e⟩ := hj.pt.isInducing.isClosed_iff.mp hi.pt.isClosed_range
  refine ⟨_,_,hj.isOpen,hs,?_⟩
  rw [ptMap_comp', Set.range_comp, ← e, Set.image_preimage_eq_inter_range]
  exact Set.inter_comm ..

/-- Every point lies under the generic point of an integral affine immersion. -/
lemma immersion_through [LocNoetherianScheme X] (x : X.Pt) :
    ∃ (A : CommAlgCat.{0} ℤ) (_ : IsDomain A) (_ : IsNoetherianRing A)
      (i : Spec A ⟶ X), Immersion i ∧ ptMap i (origin A) = x := by
  obtain ⟨B,b,hb,p,rfl⟩ := IsScheme.exists_chart x
  have := hb.isNoetherianRing
  let A := CommAlgCat.of ℤ (B ⧸ p.asIdeal)
  let φ : B ⟶ A := CommAlgCat.ofHom (Ideal.Quotient.mkₐ ℤ p.asIdeal)
  have : IsNoetherianRing A :=
    isNoetherianRing_of_surjective B _ φ.hom.toRingHom Ideal.Quotient.mk_surjective
  have hφ : Immersion (Spec.map φ) :=
    ((closedImm_spec φ).mpr Ideal.Quotient.mk_surjective).immersion
  have eq : primeMap φ ⊥ = p := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  refine ⟨A, inferInstance, inferInstance, _, hφ.comp hb.immersion, ?_⟩
  rw [ptMap_comp, ptMap_ofPoint, origin, ptMap_ptSpec_symm, eq,
    Homeomorph.apply_symm_apply]

lemma shrink_test [IsDomain A] [IsNoetherianRing A]
    {s : Set (Spec A).Pt} (h : s ∈ nhds (origin A)) :
    ∃ (B : CommAlgCat.{0} ℤ) (_ : IsDomain B) (_ : IsNoetherianRing B)
      (v : Spec B ⟶ Spec A), OpenImm v ∧ Set.range (ptMap v) ⊆ s := by
  obtain ⟨t,sub,ht,hm⟩ := mem_nhds_iff.mp h
  obtain ⟨B,b,hb,hb',r⟩ := IsScheme.exists_chart_subset ht hm
  let c : Chart (Spec A) := ⟨B,b,hb⟩
  exact ⟨_, c.isDomain_of_irreducible (reduced_spec A) ⟨_,hb'⟩,
    hb.isNoetherianRing, _, c.openImm, by rw [c.range_ptMap]; exact r.trans sub⟩

lemma locallyClosed_decide [IsDomain A] {s : Set (Spec A).Pt} (h : IsLocallyClosed s) :
    s ∈ nhds (origin A) ∨ sᶜ ∈ nhds (origin A) := by
  obtain ⟨t,w,ht,hw,rfl⟩ := h
  by_cases ht' : t.Nonempty
  · by_cases hw' : origin A ∈ w
    · left
      rw [Set.univ_subset_iff.mp (((origin_generic A).mem_closed_set_iff hw).mp hw'),
        Set.inter_univ]
      exact ht.mem_nhds (origin_mem ht ht')
    · right
      exact Filter.mem_of_superset (hw.isOpen_compl.mem_nhds hw')
        (Set.compl_subset_compl.mpr Set.inter_subset_right)
  · right
    simp [Set.not_nonempty_iff_eq_empty.mp ht']

/-- At a test affine, if the image of the generic point is in an immersion
then the map factors after shrinking. -/
lemma lift_test [IsDomain A] [IsNoetherianRing A]
    (u : Spec A ⟶ X) {i : Y ⟶ X} (hi : Immersion i)
    (h : ptMap u (origin A) ∈ Set.range (ptMap i)) :
    ∃ (B : CommAlgCat.{0} ℤ) (_ : IsDomain B) (_ : IsNoetherianRing B)
      (v : Spec B ⟶ Spec A), OpenImm v ∧ ∃ t, t ≫ i = v ≫ u := by
  rcases locallyClosed_decide ((immersion_range hi).preimage (continuous_ptMap u)) with m|m
  · obtain ⟨B,b,n,v,hv,r⟩ := shrink_test m
    refine ⟨_,b,n,_,hv,hi.exists_lift (reduced_spec B) _ ?_⟩
    rintro _ ⟨x,rfl⟩
    rw [ptMap_comp]
    exact r (Set.mem_range_self x)
  · exact (mem_of_mem_nhds m h).elim

namespace Stratified

variable {P : PullPredicate X}

/-- Test stratification on any immersion cover, without Noetherian hypotheses. -/
lemma of_immersion
    (h : ∀ x : X.Pt, ∃ (Y : Spc) (i : Y ⟶ X), Immersion i ∧ x ∈ Set.range (ptMap i) ∧
      Stratified (fun _ w => P (w ≫ i))) :
    Stratified P := by
  intro A _ _ u
  obtain ⟨_,i,hi,m,s⟩ := h (ptMap u (origin A))
  obtain ⟨_,_,_,v,hv,t,e⟩ := lift_test u hi m
  obtain ⟨_,b,n,r,hr,p⟩ := s t
  refine ⟨_,b,n,_,hr.comp hv,fun _ w => ?_⟩
  rw [Category.assoc, ← e]
  exact p w

/-- Cut the strata by an immersion. -/
lemma cut {i : Y ⟶ X} (hi : Immersion i)
    (hin : Stratified (fun _ w => P (w ≫ i)))
    (hout : Stratified (fun _ u =>
      (∀ x, ptMap u x ∉ Set.range (ptMap i)) → P u)) :
    Stratified P := by
  intro A _ _ u
  rcases locallyClosed_decide ((immersion_range hi).preimage (continuous_ptMap u)) with m|m
  · have h := mem_of_mem_nhds m
    obtain ⟨_,_,_,v,hv,t,e⟩ := lift_test u hi h
    obtain ⟨_,b,n,r,hr,p⟩ := hin t
    refine ⟨_,b,n,_,hr.comp hv,fun _ w => ?_⟩
    rw [Category.assoc, ← e]
    exact p w
  · obtain ⟨_,_,_,v,hv,k⟩ := shrink_test m
    obtain ⟨_,b,n,r,hr,p⟩ := hout (v ≫ u)
    refine ⟨_,b,n,_,hr.comp hv,fun _ w => p w fun x => ?_⟩
    rw [ptMap_comp, ptMap_comp, ptMap_comp]
    exact k (Set.mem_range_self _)


lemma through [LocNoetherianScheme X] (h : Stratified P) (x : X.Pt) :
    ∃ (A : CommAlgCat.{0} ℤ) (_ : IsDomain A) (_ : IsNoetherianRing A)
      (i : Spec A ⟶ X), Immersion i ∧ x ∈ Set.range (ptMap i) ∧
        ∀ ⦃W⦄ (w : W ⟶ Spec A), P (w ≫ i) := by
  obtain ⟨_,_,_,i,hi,rfl⟩ := immersion_through x
  obtain ⟨_,b,n,v,hv,p⟩ := h i
  obtain ⟨z,e⟩ := origin_mem hv.isOpen (Set.range_nonempty _)
  exact ⟨_,b,n,_,hv.immersion.comp hi,⟨z,by rw [ptMap_comp,e]⟩,p⟩

end Stratified

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
