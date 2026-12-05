module

public import OAI.AlgebraicTopology.AugmentedSingular.Curves

namespace OAI

@[expose] public section

/-!
Path chains compute ordinary homology in degrees zero and one. These are degrees one and two
of the augmented complex.
-/
set_option autoImplicit false
noncomputable section
namespace AlgebraicTopology.AugmentedSingular.Paths
open Function Metric Set Filter Topology TopologicalSpace ContinuousMap AugmentedComplex AugmentedComplex.Subcomplex Suspension LinearMap PathDescent
open scoped unitInterval
universe u v
variable {k : Type u} [CommRing k] {X : Type v} [TopologicalSpace X]

section
variable (b : X) [PathConnectedSpace X]

def basepointMap (b : X) : ChainGroup k X 0 →ₗ[k] ChainGroup k X 1 :=
    linearExtension (fun _ => pointChain b)
lemma boundary_pathContraction (x : ChainGroup k X 1) : (chain k X).d
    (pathContraction b x) = x-basepointMap b ((chain k X).d x) := by
 refine DFunLike.congr_fun (show (chain k X).d ∘ₗ pathContraction b=LinearMap.id - basepointMap b ∘ₗ (chain k X).d from ?_) x
 apply ext_on_simplices; intro v; change (chain k X).d (pathContraction b (basis v)) = basis v-_
 change (chain k X).d (pathContraction b (basis v)) = basis v-basepointMap b ((chain k X).d (basis v))
 rw [emptySimplex, basepointMap, linearExtension_basis];
 obtain ⟨a, ha⟩ : ∃ a, v = ContinuousMap.const _ a := ⟨_, constant_zeroSimplex v⟩; rw [ha]; exact (show (chain k X).d (pathContraction b (pointChain a)) = pointChain a-pointChain b by rw [pathContraction_point, boundary_basedPathChain])

lemma vanishes_reduced_zero : (chain k X).Vanishes 1 := by
 let b := Classical.arbitrary X; intro x h; refine ⟨pathContraction b x, ?_⟩; rw [boundary_pathContraction, (Cycle.iff_d_eq_zero _).mp h, map_zero, sub_zero]

-- unreduced H₀.S.A.
def augmentationMap : (ordinary k X).M 0 →ₗ[k] ChainGroup k X 0 := (chain k X).d
def augmentationHomology : homology k X 0 →ₗ[k] ChainGroup k X 0 :=
 ((ordinary k X).boundary 0).liftQ (augmentationMap.comp ((ordinary k X).Z 0).subtype) fun x hx => by
   obtain ⟨y, e⟩ := (show (ordinary k X).IsBoundary x.1 from hx); change augmentationMap x.val = 0; rw [← e]; exact (chain k X).sq y

lemma hom0 : Nonempty (homology k X 0 ≃ₗ[k] k) := by
 let l : ChainGroup k X 0 ≃ₗ[k] k := Finsupp.uniqueLinearEquiv k (α:=Simplex X 0) k default
 refine ⟨(LinearEquiv.ofBijective augmentationHomology ?_).trans l⟩
 constructor
 · intro x y h; obtain ⟨x, hx, rfl⟩ := eq_class x; obtain ⟨y, hy, rfl⟩ := eq_class y; apply (class_eq ..).2
   exact vanishes_reduced_zero (show ChainGroup k X 1 from x-y) ((Cycle.iff_d_eq_zero _).mpr (by change augmentationMap (x-y) = 0; rw [map_sub]; exact sub_eq_zero.mpr h))
 intro y; obtain ⟨x, r⟩ := Suspension.vanishes_augmentation_of_nonempty y (Cycle.degree_zero _); exact ⟨homologyClass x (Cycle.degree_zero (A := ordinary k X) x), r⟩
end
variable [SimplyConnectedSpace X]
lemma boundary_after_pathContraction (b : X) (x : ChainGroup k X 2) : (chain k X).IsBoundary
    (x-pathContraction b ((chain k X).d x)) := by
 refine FaceSystem.mem_of_support (f:=.id-pathContraction b ∘ₗ (chain k X).d) (L:=LinearMap.range (chain k X).d) ?_ x
 intro a; change (chain k X).IsBoundary (basis a-pathContraction b ((chain k X).d (basis a)))
 obtain ⟨c, rfl⟩ := exists_curve_of_simplex a
 change (chain k X).IsBoundary (pathChain c-pathContraction b ((chain k X).d (pathChain c)))
 rw [boundary_pathChain, map_sub, pathContraction_point, pathContraction_point]; let P := asPath c; let A := chosenPath b (c 0)
 let W := (isBoundary_trans_sub A P (k := k)).add (isBoundary_sub_of_homotopic (SimplyConnectedSpace.paths_homotopic (A.trans P) (chosenPath b (c 1))))
 rw [show pathChain c-(basedPathChain (chosenPath b (c 1))-basedPathChain (chosenPath b (c 0))) = basedPathChain A+basedPathChain P-basedPathChain (A.trans P)+(basedPathChain (A.trans P)- (basedPathChain (chosenPath b (c 1)) : ChainGroup k X _)) by change basedPathChain P-(basedPathChain (chosenPath b (c 1))-basedPathChain A) = _; abel]; exact W
lemma vanishes_first_homology : (chain k X).Vanishes 2 := by
 intro x h; have Q := boundary_after_pathContraction (Classical.arbitrary X) x; rwa [(Cycle.iff_d_eq_zero _).mp h, map_zero, sub_zero] at Q
end AlgebraicTopology.AugmentedSingular.Paths

end

end

end OAI
