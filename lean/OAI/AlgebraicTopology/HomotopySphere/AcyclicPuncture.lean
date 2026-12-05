module

public import OAI.AlgebraicTopology.HomotopySphere.PuncturedManifold
public import OAI.AlgebraicTopology.LocalHomology.Orientation

/-! Simple connectivity and acyclicity of the puncture. -/

namespace OAI

@[expose] public section
/-!
# Puncture receives a homotopical extension characterization
-/
namespace AlgebraicTopology.HomotopySphere
open Function Set Filter Topology TopologicalSpace Metric VanKampen
open scoped VanKampen Function unitInterval
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X]
open LocalHomology SingularChains SingularChains.Chains RelativeChains
structure BallChart (X : Type) [TopologicalSpace X] where
 f : fourSpace → X
 openEmbedding : IsOpenEmbedding f
namespace BallChart
variable (s : BallChart X)
abbrev center := s.f 0
abbrev chartImage : Set X := range s.f
abbrev puncture : Set X := puncturedSet s.center
omit [T2Space X] in
lemma puncture_union_image : s.puncture ∪ s.chartImage = univ :=
    eq_univ_of_forall fun x => by by_cases v : x = s.f 0; subst x; exact Or.inr (mem_range_self _); exact Or.inl v
omit [T2Space X] in
lemma image_puncture : s.f '' (puncturedSet (0 : fourSpace)) = s.puncture ∩ s.chartImage := by
 ext x; constructor; rintro ⟨x, v, rfl⟩; exact ⟨fun e => v (s.openEmbedding.injective e), mem_range_self x⟩; rintro ⟨t, x, rfl⟩; exact ⟨x, fun v => t (congrArg _ v), rfl⟩
variable (h : HasEuclideanAtlas X (3+1))
variable [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
include h
omit h [CompactSpace X] in
lemma simplyConnected_puncture : SimplyConnectedSpace (↥ s.puncture) := by
 let : ContractibleSpace (↥ s.chartImage) := s.openEmbedding.isEmbedding.toHomeomorph.symm.contractibleSpace; have : SimplyConnectedSpace (↥(s.puncture ∩ s.chartImage)) := by rw [← s.image_puncture]; exact (s.openEmbedding.isEmbedding.homeomorphImage (puncturedSet (0 : fourSpace))).toHomotopyEquiv.simplyConnectedSpace_iff.mp puncturedSpace.simplyConnected
 exact simplyConnected_of_union isOpen_compl_singleton s.openEmbedding.isOpen_range s.puncture_union_image
-- use H3 criterion to get acyclic of puncture.For positive n≠4 all local refine.
variable (t : ∀ i, i+1 ≠ 4 → Subsingleton (Homology ℤ X (i+1)))
include t
lemma bijective_local_map (n : ℕ) : Bijective
    ((subcomplexOf ℤ s.puncture).quotientMap.homologyMap (n+1)) := by
 by_cases h₄ : n = 3; subst n; exact Orientation.bijective_toStalk ℤ h s.center
 have : Subsingleton ((singularComplex ℤ X).H (n+1)) := t n (by omega); have : Subsingleton ((subcomplexOf ℤ s.puncture).quotientComplex.H (n+1)) := HomologyAt.vanishes_elsewhere ℤ h s.center _ (by omega); exact ⟨fun x y _ => Subsingleton.elim .., fun x => ⟨0, Subsingleton.elim ..⟩⟩
lemma acyclic_puncture (n : ℕ) : Subsingleton (Homology ℤ (↥ s.puncture) (n+1)) := by
 let U : Set X := s.puncture; let A := subcomplexOf ℤ U; let v := bijective_local_map s h t n; let p := bijective_local_map s h t (n+1); have e : A.shortExact.connectingMap (n+1) = 0 := (LinearMap.surjective_iff_eq_zero_of_exact (A.shortExact.exact_right _)).1 p.2
 have f : A.inclusion.homologyMap (n+1) = 0 := (LinearMap.injective_iff_eq_zero_of_exact (A.shortExact.exact_middle _)).1 v.1
 have i := (LinearMap.injective_iff_eq_zero_of_exact (A.shortExact.exact_left _)).2 e; have : Subsingleton (A.complex.H (n+1)) := ⟨fun x y => i (by rw [f]; rfl)⟩; exact (SingularChains.Rel.subspaceHomologyEquiv ℤ U (n+1)).injective.subsingleton
omit t
omit [T2Space X] [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
lemma locallyEuclidean_open {V : Set X} (o : IsOpen V) : LocallyEuclidean (↥V) := by
 intro x; obtain ⟨f, t⟩ := h x.val; let e := f.prop.toOpenPartialHomeomorph f.val; let : Nonempty V := ⟨x⟩; let K := o.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _; have l : x ∈ K.source := by rw [show K.source = univ from o.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_source _]; exact mem_univ _
 have k : K x = x.val := rfl; refine ⟨4, K.trans e.symm, l,?_⟩; change K x ∈ e.target; rw [k]; exact f.prop.toOpenPartialHomeomorph_target _ ▸ t
include t in
/-- any compact inclusion null in the punctured space. -/
lemma maps_to_puncture_nullHomotopic {Z : Type} [TopologicalSpace Z] [T2Space Z]
    [CompactSpace Z] [SecondCountableTopology Z] (x : s.puncture) (f : C(Z, s.puncture)) : Nonempty
    (f.Homotopy (.const _ x)) := by have := simplyConnected_puncture s; exact LocallyEuclidean.nullHomotopic_of_acyclic (locallyEuclidean_open h isOpen_compl_singleton) x (acyclic_puncture s h t) f
omit [T2Space X] [CompactSpace X] [LocallyPathConnectedSpace X] in
lemma exists_chart : Nonempty (BallChart X) := by
 let x := Classical.arbitrary X; obtain ⟨f, t⟩ := h x; let g := (LocalHomology.Suspension.splitCoordinates 3).symm; exact ⟨⟨f.val ∘ g, f.prop.comp g.isOpenEmbedding⟩⟩
end BallChart
end
end AlgebraicTopology.HomotopySphere

end

end OAI
