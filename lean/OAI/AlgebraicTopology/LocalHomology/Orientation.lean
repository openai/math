module

public import OAI.AlgebraicTopology.LocalHomology.GlobalSections

/-! Orientations and vanishing of homology one degree below the top dimension. -/

namespace OAI

@[expose] public section
/-!
# Orientability class selection and 1-below-top duality by relative chains
Deduces the indicated part of the duality calculation (not a cap product statement).
-/
namespace AlgebraicTopology.LocalHomology
open Set Function Topology Filter Metric SingularChains Chains Rel
open RelativeChains PrimitiveGerms
noncomputable section
variable {R X : Type*} [CommRing R] [TopologicalSpace X] [T2Space X] {n : ℕ}
variable (R) [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
variable (H : HasEuclideanAtlas X (n+1))
namespace Orientation
omit [T2Space X] [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
lemma complementChains_univ (n : ℕ) : complementChains R (univ : Set X) n =⊥ := by
 unfold complementChains; rw [compl_univ]; change carrier R _ =⊥; rw [show simplicesIn (∅: Set X) n =∅ from eq_empty_of_forall_notMem (fun _ w => w (vertex 0)), carrier, Finsupp.supported_empty]
omit [T2Space X] [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
lemma boundaries_univ (x : Chains R X n) : x ∈ boundaries R Set.univ n ↔ x ∈ LinearMap.range
    (boundary R n) := by
 rw [mem_boundaries_iff]; constructor; rintro ⟨y, v⟩; rw [complementChains_univ, Submodule.mem_bot, sub_eq_zero] at v; exact ⟨y, v.symm⟩; rintro ⟨y, rfl⟩; exact ⟨y, by simp⟩
include H in
omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
theorem vanishes_above_dimension (j : ℕ) (h : n+1<j) : Subsingleton (Homology R X j) := by
 rw [Homology, ChainComplex.void_iff]; intro x v; apply (boundaries_univ R x).1; apply (void_iff R _ _).1 (HomologyAt.subsingleton_above_dimension R H isCompact_univ j h); exact (complementComplex R univ).quotientMap.cycles v
omit [T2Space X] [CompactSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
lemma zero_primitive_iff {x : Chains R X (n+1)} : IsPrimitive univ 0 x ↔ x ∈
    (singularComplex R X).Z (n+1) := by rw [IsPrimitive, complementChains_univ, Submodule.mem_bot, sub_zero]; exact ((singularComplex R X).cycle_succ_iff ..).symm
abbrev toLocalHomology (x : X) : Homology R X (n+1) →ₗ[R] HomologyAt R X {x} (n+1) :=
    (complementComplex R {x}).quotientMap.homologyMap _
include H in
lemma bijective_toStalk (x : X) : Bijective (toLocalHomology R (n := n) x) := by
 let z := (0 : Chains R X n); have v := PrimitiveClass.mono (z := z) H (Submodule.zero_mem _) x; constructor
 · apply (ChainMap.inj_H _ _).2; intro c h k; change Chains R X (n+1) at c; have w : c-(0 : Chains R X (n+1)) ∈ boundaries R {x} (n+1) := by rw [sub_zero]; exact k
   have hc := (zero_primitive_iff R).2 h; have hv := (zero_primitive_iff R).2 (Submodule.zero_mem ((singularComplex R X).Z (n+1))); have hw : PrimitiveClass.ofPrimitive z univ c hc = PrimitiveClass.ofPrimitive z univ 0 hv := v.1 (by erw [PrimitiveClass.toLocalHomology, PrimitiveClass.restrict_class_of_chain, PrimitiveClass.restrict_class_of_chain, PrimitiveClass.equal_iff]; exact w)
   erw [PrimitiveClass.equal_iff, sub_zero] at hw; exact (boundaries_univ R c).1 hw

 · apply (ChainMap.sur_H _ _).2; intro c h; obtain ⟨y, rfl⟩ := (complementComplex R {x}).shortExact.sur _ c; obtain ⟨c, e⟩ := v.2 (PrimitiveClass.ofPrimitive z _ y ((cycle_iff_relative_boundary_zero _ _).1 h)); obtain ⟨t, a, rfl⟩ := PrimitiveClass.exists_representative z c; have d := (PrimitiveClass.equal_iff z t y (RelativeChains.restrict_primitive (subset_univ _) a) ((cycle_iff_relative_boundary_zero _ _).1 h)).1 e; refine ⟨t, (zero_primitive_iff R).1 a,?_⟩; change quotientMap R {x} (n+1) t-quotientMap R {x} _ y ∈ _; erw [← map_sub]; exact d
def orientation (x : X) : Homology R X (n+1) ≃ₗ[R] R :=
    (LinearEquiv.ofBijective (toLocalHomology R x) (bijective_toStalk R H x)).trans (HomologyAt.rank_one_top R H x).some
include H in
theorem vanishes_below_top : Subsingleton (Homology R X n) := by
 rw [Homology, ChainComplex.void_iff]; intro x h; change Chains R X n at x; let p := Classical.arbitrary X; let q : PrimitiveClass x {p} := (PrimitiveClass.stalk_nonempty x H h p).some; obtain ⟨b, _⟩ := (PrimitiveClass.mono H h p).2 q; obtain ⟨y, k, rfl⟩ := PrimitiveClass.exists_representative x b; refine ⟨y, ?_⟩; rw [IsPrimitive, complementChains_univ, Submodule.mem_bot, sub_eq_zero] at k; exact k
end Orientation
end
end AlgebraicTopology.LocalHomology

end

end OAI
