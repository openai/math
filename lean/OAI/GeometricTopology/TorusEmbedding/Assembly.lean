module

public import OAI.GeometricTopology.TorusEmbedding.SupportedMaps

/-! Supported disjoint replacements supply a refinement of the corresponding attaching region. -/

namespace OAI

@[expose] public section

namespace GeometricTopology.TorusEmbedding
open Set Function Metric Filter Topology TopologicalSpace SmoothEmbedding InvarianceOfDomain TorusSubdivision Point _root_.OAI.GeometricTopology.Shrinking
open scoped TorusSubdivision InvarianceOfDomain.Point
set_option autoImplicit false
noncomputable section
variable {K U V : Set ComplexPlanePair} {p : TorusParametrization} {H : InvariantCondition} {I T : HeightInterval} {δ : ℝ}
  {a : RadiusProfile I} {b : RadiusProfile T} {k : TorusSubdivision.IntervalSubdivision I}

namespace SupportedEmbedding
variable (u : SupportedEmbedding H p K)

def attachingRegion : AttachingRegion where
 carrier := compactify '' K
 attachingMap := p.attachingMap
 embedding := p.isEmbedding_attachingMap
 compact := u.isCompact.image isOpenEmbedding_compactify.continuous
 maps_into x := mem_image_of_mem compactify (u.maps_into (show torusPoint (circleEquiv x.1) (squareHomeomorph.symm x.2.val) ∈ TorusEmbedding.solidTorus 1 from by simp [ball_bound]))
 avoids_interior x := by
   rw [inside_map _ isOpenEmbedding_compactify]
   exact fun a => u.avoids_interior (show torusPoint (circleEquiv x.1) (squareHomeomorph.symm x.2.val) ∈ TorusEmbedding.solidTorus 1 from by simp [ball_bound]) (isOpenEmbedding_compactify.injective.mem_set_image.mp a)
lemma interior_region : interior u.attachingRegion.carrier = compactify '' interior K :=
    inside_map _ isOpenEmbedding_compactify
end SupportedEmbedding
namespace InvariantCondition
def AdmitsEmbedding (p : InvariantCondition) (x : AttachingRegion) : Prop :=
    ∃ K q, ∃ (g : SupportedEmbedding p q K), x = g.attachingRegion
end InvariantCondition
variable (u : SupportedEmbedding H p K) (q : DisjointReplacements k p (interior K) H δ a)
namespace DisjointReplacements.SupportedMotions
variable (r : SupportedMotions q) (b : DisjointBallSupports q r)
abbrev φ := compactify ∘ r.val
lemma f_anchor (x y : SquareBoundary) (s) (w : s ∈ I.closedInterval) :
   φ q r (radialPoint p x y (a.r s)) = u.attachingRegion.attachingMap (x, a.disk y w) := by
 rw [show u.attachingRegion.attachingMap = p.attachingMap from rfl, p.attachingMap_polar]
 exact congrArg compactify (r.prop.apply_of_notMem _ (u.admissible.outside_region _ (solidTorus_needle (radius_mem a s w))))
lemma isOpenEmbedding_motion : IsOpenEmbedding (φ q r) :=
    isOpenEmbedding_compactify.comp r.val.homeomorph.isOpenEmbedding
abbrev patchGraph (i) : CompactGraph
    ((q.replacement i).tori.drilledTorus ×ˢ i.val.closedInterval) (φ q r '' q.patch i) :=
 let v := (q.replacement i).patch.identification
 v.trans (CompactGraph.ofInjection v.ran_compact (φ q r) (isOpenEmbedding_motion q r).continuous.continuousOn rfl (isOpenEmbedding_motion q r).injective.injOn)
theorem attachingBand i : (φ q r '' q.patch i) \ interior u.attachingRegion.carrier ⊆
    {z| ∃ (x y : SquareBoundary) (s : ℝ) (h : s ∈ i.val.closedInterval), z = u.attachingRegion.attachingMap (x, a.disk y (subinterval_subset i h))} := by
 rintro _ ⟨⟨y, v, rfl⟩, f⟩
 obtain ⟨z, y', t, v', w⟩ := (q.replacement i).patch.outside_subset ⟨v, (fun l => f (u.interior_region ▸ mem_image_of_mem compactify ((r.prop.mem_iff _).2 l)))⟩
 exact ⟨z, y', t, v', (congrArg (φ q r) w).trans (f_anchor u q r _ _ _ (subinterval_subset i v'))⟩
theorem moves_patch_into_region i : φ q r '' q.patch i ⊆ u.attachingRegion.carrier := by
 intro x t; by_cases H : x ∈ interior u.attachingRegion.carrier; exact interior_subset H
 obtain ⟨z, y, s, v, rfl⟩ := attachingBand u q r i ⟨t, H⟩; exact u.attachingRegion.maps_into _

abbrev coverBall i := compactify '' closedBall (b.center i) (b.radius i)
lemma coverBall_subset i : coverBall q r b i ⊆ interior u.attachingRegion.carrier :=
    u.interior_region.symm ▸ image_mono (b.bin i)
theorem subset_coverBall i : (b.bank i).attachingRegion.carrier ⊆ interior (coverBall q r b i) := by
 rw [coverBall, inside_map _ isOpenEmbedding_compactify, interior_closedBall _ (b.pos i).ne']; exact image_mono (b.service i)

def perforatedBand (i : k.intervals) :
    PerforatedBand u.attachingRegion a H.AdmitsEmbedding i.val (subinterval_subset i) where
 Index := (q.replacement i).Index
 tori := (q.replacement i).tori
 patch := φ q r '' q.patch i
 identification := patchGraph q r i
 patch_subset := moves_patch_into_region u q r i
 outer_boundary x y s h := by
   have g := (q.replacement i).patch.outer_boundary x y s h
   exact ⟨_, g, CompactGraph.ofInjection_iff.mpr ⟨(q.replacement i).patch.identification.mem_target g, f_anchor u q r x y s (subinterval_subset i h)⟩⟩
 frontier_subset := attachingBand u q r i
 child v := (b.bank ⟨i, v⟩).attachingRegion
 refinable v := ⟨_, _, b.bank _, rfl⟩
 profile := (q.replacement i).profiles
 child_boundary j x y s h := by
   have g := (q.replacement i).patch.child_boundary j x y s h
   refine ⟨_, g, CompactGraph.ofInjection_iff.mpr ⟨(q.replacement i).patch.identification.mem_target g,?_⟩⟩; exact
      (TorusParametrization.attachingMap_polar (((q.replacement i).child j).composeMotion r.val) ((q.replacement i).profiles j) x y s h).symm
 childBall v := ⟨_, CoordinateBall.coordinateBall_image (by simp [ComplexPlanePair]) isOpenEmbedding_compactify _ (b.pos ⟨i, v⟩), coverBall_subset u q r b _⟩
 child_subset v := subset_coverBall q r b ⟨i, v⟩
 interior_disjoint v := by
   rw [(b.bank ⟨i, v⟩).interior_region, image_comp]; exact disjoint_iff_inter_eq_empty.mp (disjoint_image_of_injective isOpenEmbedding_compactify.injective (b.low ⟨i, v⟩))
 plugs := (q.replacement i).has_plug

def bandRefinement : BandRefinement H.AdmitsEmbedding u.attachingRegion I a k δ where
 band := perforatedBand u q r b
 patches_disjoint i j d := disjoint_image_of_injective (isOpenEmbedding_motion q r).injective ((q.disjoint d).mono
   (show q.patch i ⊆ (q.replacement i).patchRegion from subset_union_left) (show q.patch j ⊆ (q.replacement j).patchRegion from subset_union_left))
 patches_avoid_children i j d l := by
   change Disjoint (compactify '' b.regions ⟨i, l⟩) ((compactify ∘ r.val) '' q.patch j); rw [image_comp]
   exact disjoint_image_of_injective isOpenEmbedding_compactify.injective (b.upper ⟨i, l⟩ j d)
 balls_disjoint i j h := disjoint_image_of_injective isOpenEmbedding_compactify.injective (b.disjoint (i := i) h)
 small_tori i := (q.replacement i).diameter_bound
 small_balls i v := by
   rintro _ ⟨x, v, rfl⟩ _ ⟨y, q, rfl⟩; exact b.width _ _ v _ q
end DisjointReplacements.SupportedMotions

namespace InvariantCondition
theorem refinable (h : H.AdmitsIteratedReplacement) : Refinable H.AdmitsEmbedding := by
 rintro t ⟨K, p, u, rfl⟩ I a k δ v
 obtain ⟨q⟩ := DisjointReplacements.exists_localReplacements (k := k) (a := a) h u.admissible u.satisfies v
 obtain ⟨d, f⟩ := q.exists_disjointEnclosures v isOpen_interior
 exact ⟨DisjointReplacements.SupportedMotions.bandRefinement u q d f.some⟩
end InvariantCondition
end
end GeometricTopology.TorusEmbedding

end

end OAI
