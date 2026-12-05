module

public import OAI.GeometricTopology.TorusCompression.Composition

namespace OAI

@[expose] public section

namespace GeometricTopology.TorusCompression
open Function Set Filter Topology TopologicalSpace Metric TorusEmbedding TorusSubdivision _root_.OAI.GeometricTopology.Shrinking InvarianceOfDomain
open scoped InvarianceOfDomain.Point TorusSubdivision
set_option autoImplicit false
noncomputable section
variable {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)] {q : TorusParametrization}

def attachingImage (p : TorusParametrization) := p '' TorusEmbedding.solidTorus 1
lemma root_rim {x : SquareBoundary} {y : SquareBoundary} {r} (w : r ∈ Ioo 0 1) :
    radialPoint q x y r ∈ attachingImage q := mem_image_of_mem _ (cap_in (solidTorus_needle w))

structure Cut (q : TorusParametrization) (ι : Type) where
 K : Set ComplexPlanePair
 childEmbeddings : ι → TorusParametrization
 compact : IsCompact K
 boundary : Set ComplexPlanePair
 boundary_subset : boundary ⊆ K
 compact_boundary : IsCompact boundary
 attachment_subset : attachingImage q ⊆ K
 final_le i : attachingImage (childEmbeddings i) ⊆ K
 flavor i : Disjoint (attachingImage q) (attachingImage (childEmbeddings i))
 disjoint_roots : Pairwise (Disjoint on attachingImage ∘ childEmbeddings)
abbrev ChildCuts {q} (a : Cut q ι) := ∀ i, Cut (a.childEmbeddings i) (κ i)
structure CompatibleCuts (a : Cut q ι) (b : ChildCuts (κ := κ) a) : Prop where
 fits i : a.K ∩ (b i).K ⊆ attachingImage (a.childEmbeddings i)
 top : Pairwise (Disjoint on fun i => (b i).K)

namespace CompatibleCuts
variable {a : Cut q ι} {b : ChildCuts (κ := κ) a} (r : CompatibleCuts a b)
include r
omit [Finite ι] [∀ (i : ι), Finite (κ i)] in
lemma disjoint_parent_attachment i : Disjoint (attachingImage q) (b i).K :=
    disjoint_left.mpr fun _ u d => disjoint_left.mp
 (a.flavor i) u (r.fits i ⟨a.attachment_subset u, d⟩)
omit [Finite ι] [∀ (i : ι), Finite (κ i)] in
lemma disjoint_child_attachment i j : Disjoint a.K (attachingImage ((b i).childEmbeddings j)) :=
    disjoint_left.mpr fun _ u d => disjoint_left.mp
 ((b i).flavor j) (r.fits i ⟨u, (b i).final_le j d⟩) d
end CompatibleCuts

variable (a : Cut q ι) (b : ChildCuts (κ := κ) a) (r : CompatibleCuts a b)

def CompatibleCuts.composeCuts : Cut q (Σ i, κ i) where
 K := a.K ∪⋃ i, (b i).K
 childEmbeddings i := (b i.1).childEmbeddings i.2
 compact := a.compact.union (isCompact_iUnion (fun i => (b i).compact))
 boundary := a.boundary ∪⋃ i, (b i).boundary
 boundary_subset := union_subset_union a.boundary_subset (iUnion_mono (fun i => (b i).boundary_subset))
 compact_boundary := a.compact_boundary.union (isCompact_iUnion (fun i => (b i).compact_boundary))
 attachment_subset := a.attachment_subset.trans subset_union_left
 final_le i := ((b i.1).final_le i.2).trans ((subset_iUnion (fun i => (b i).K) i.1).trans subset_union_right)
 flavor i := (r.disjoint_parent_attachment i.1).mono_right ((b i.1).final_le i.2)
 disjoint_roots j k v := by
   rcases j with ⟨j, k'⟩; rcases k with ⟨k, v'⟩
   by_cases h : j = k
   · subst k; exact (b j).disjoint_roots (show k' ≠ v' from fun w => v (w ▸ rfl))
   exact (r.top h).mono ((b j).final_le k') ((b k).final_le v') -- fix

namespace Cut
abbrev boundaryParametrization (q : TorusParametrization) {T : HeightInterval}
    (d : RadiusProfile T) (x : ComplexPlanePair) :=
    ∃ (θ ψ : SquareBoundary) (t : ℝ), t ∈ T.closedInterval ∧ x = radialPoint q θ ψ (d.r t)

structure Realization (C : DisjointTori ι) {T} (d : RadiusProfile T) (a : Cut q ι) where
 patch : Set ComplexPlanePair
 patch_subset : patch ⊆ a.K
 identification : CompactGraph (C.drilledTorus ×ˢ T.closedInterval) patch
 attach x y s (h : s ∈ T.closedInterval) : identification.rel ((circlePoint x, y), s) (radialPoint q x y (d.r s))
 plug i x y s (h : s ∈ T.closedInterval) : identification.rel ((C.charts i).e (circlePoint x, y), s) (radialPoint (a.childEmbeddings i) x y (d.r s))
 intersection_subset : patch ∩ attachingImage q ⊆ boundaryParametrization q d
 footUpper i : patch ∩ attachingImage (a.childEmbeddings i) ⊆ boundaryParametrization (a.childEmbeddings i) d

def Realizable (A : Cut q ι) (C : DisjointTori ι) : Prop :=
 ∀ V, IsOpen V → A.boundary⊆ V → ∀ᶠ ε in 𝓝[<] (1:ℝ), ∀ T : HeightInterval, ∀ d : RadiusProfile T, ε < d.r T.a → ∃ x : Realization C d A,x.patch⊆ V
end Cut
end
end GeometricTopology.TorusCompression

end

end OAI
