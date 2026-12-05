module

public import OAI.DifferentialTopology.Handles.TowerModel.Realization

/-! The surface compression criterion gives torus cuts of arbitrarily large depth. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.TowerModel
open GeometricTopology (CircleHomeomorphism SquareBoundary CompactGraph Plane)
open GeometricTopology.TorusSubdivision
open GeometricTopology.TorusEmbedding (circleEquiv squareHomeomorph radialPoint TorusParametrization UnitCircle circleCoord polarPoint)
open GeometricTopology.TorusCompression (AdmitsAngularControl HasPlugs Cut attachingImage)
open GeometricTopology.TorusInsertion
open scoped ContDiff
open GeometricTopology.TorusCompression (IteratedCut ReplacementStep AdmitsArbitraryDepth)

variable {U V : Set complexTwoSpace} {p : TorusParametrization} {n : ℕ}

lemma exists_rescaled_root (v : p.AdmissibleRegion U) (o : IsOpen V) (h : p '' attachingCircle ⊆ V) :
 ∀ᶠs:ℝ in 𝓝[>] 0,∀(a:0<s)(b:s≤1),(p.scale s a b).AdmissibleRegion (U∩V):=by
 have q:∀ᶠx in 𝓝ˢ attachingCircle,p x∈U∩V ↔ ‖x.1‖<1:= by
   apply eventually_nhdsSet_iff_forall.mpr
   intro x b
   filter_upwards[v.near_inner _ (collar_subset_cap b), ((DiffeoOn.flat.mpr p.smooth_embedding).smoothAt _
      (GeometricTopology.TorusEmbedding.cap_in (collar_subset_cap b))).continuousAt.eventually (o.eventually_mem (h (mem_image_of_mem _ b)))]
    with x c d using (and_iff_left d).trans (c.trans (GeometricTopology.TorusEmbedding.mem_openDiskCylinder _))
 exact ((eventually_of_collar q).filter_mono nhdsWithin_le_nhds).mono fun _ j a b =>
    admissibleRegion_of_collarFits (v.isOpen.inter o) (p := p.scale _ a b) j

lemma exists_pattern_realizing_depth (n) :∃ d, RealizesDepth (paddedPattern d++[.uncapped]) n := by
 induction n with
 | zero =>
   use []
   exact (RealizesDepth.step (RealizesDepth.step (RealizesDepth.step (RealizesDepth.step RealizesDepth.last (Or.inl ⟨rfl, rfl⟩))
         (Or.inl ⟨rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩)) (Or.inl ⟨rfl, rfl⟩))
 | succ n h =>
   obtain ⟨d, k⟩ := h
   exact ⟨.uncapped::d, RealizesDepth.step k (Or.inr ⟨rfl, rfl⟩)⟩

theorem exists_scaled_realization (fern : CompressionCriterion) (n) (v : p.AdmissibleRegion U)
    (f : SupportsTower.condition p U) :
   ∃ (x : Tower), x.Admissible ∧ x.interiorSupport ⊆ U ∧ (∃ d, x.HasLevels (paddedPattern d)) ∧ AgreesOnCollar p x.attachingBoundary.chart ∧
   ∃ (hi : ℝ) (h : 0<hi) (q : hi ≤ 1), Nonempty (StageRealization (p.scale hi h q) U x.support n) := by
 obtain ⟨x, b, u, l, ps, g⟩ := f
 obtain ⟨d, r⟩ := exists_pattern_realizing_depth n
 obtain ⟨y, a, c, t, w⟩ := b.extend_over_pair (ps := ps) v.isOpen u (by simpa[paddedPattern, List.append_assoc] using g)
    (((d++[.partiallyCapped,.partiallyCapped])++[.uncapped])++terminalPattern)
 have j := l.transfer t
 have k := exists_matching_scale j (exists_realization_at_depth fern r ⟨v.isOpen, a, c, j.enters v⟩ w)
 obtain ⟨s, pos, h, δ, t₀, w, o⟩ := k.exists
 obtain ⟨z, ⟨L⟩⟩ := o _ w
 obtain ⟨q, _, g, d₀,-, e⟩ := Tower.split_hasLevels z.levels
 have i := d₀.pack (e ▸ z.admissible)
 have l': AgreesOnCollar p z.tower.attachingBoundary.chart := j.transfer z.compatible
 refine ⟨q, i.rootAdmissible, (show q.interiorSupport ⊆ z.tower.interiorSupport from e ▸ d₀.interior_subset_graft).trans (z.interior_subset.trans c), ⟨d, g⟩,?_,
     s, pos, h, L.restrict_protected (show q.support ⊆ z.tower.support from e ▸ d₀.subset_graft) ⟩
 exact l'.transfer (e.symm ▸ d₀.entrance.symm)

theorem arbitraryDepth_of_compressionCriterion (fern : CompressionCriterion) :
    AdmitsArbitraryDepth SupportsTower := by
 intro p U v f
 apply Eventually.frequently
 apply Eventually.of_forall
 intro n
 obtain ⟨x, d, u, g, j, hi, pos, q, ⟨B⟩⟩ := exists_scaled_realization fern n v f
 have D : IsClosed (B.cut.boundary ∪⋃i, B.neighborhoods i) :=
     B.cut.compact_boundary.isClosed.union (isClosed_iUnion_of_finite fun i => (B.admissible i).movable.compact.isClosed)
 obtain ⟨L, o, r, k⟩ := normal_exists_closure_subset x.compact_support.isClosed D.isOpen_compl (disjoint_left.mp
    (disjoint_union_right.mpr ⟨B.disjointFromBoundary.symm, disjoint_iUnion_right.mpr B.avoids⟩))
 have a : p '' attachingCircle ⊆ L := by rw[root_eq j]; exact x.inlet_subset.trans r
 obtain ⟨s, t, m⟩ := ((exists_rescaled_root v o a).and (Ioo_mem_nhdsGT pos)).exists

 refine ⟨{
   V := U ∩ L
   lo := s
   hi := hi
   pos := m.1
   inner := m.2
   top := q
   Index := B.Index
   cut := B.cut
   exterior_subset_attachment := B.exteriorSubset
   iterated := B.depth
   child := B.neighborhoods
   ready := B.admissible
   disjoint_children := B.pairwiseDisjoint
   admissible := t m.1 _
   region_subset := inter_subset_left
   closure_disjoint := disjoint_left.mpr fun _ h w => k (closure_mono inter_subset_right h) (Or.inl w)
   disjoint_child := fun i => disjoint_left.mpr fun z h w => k (subset_closure h.2)
             (Or.inr (mem_iUnion.mpr ⟨i, w⟩))
   admissible_inner := ⟨_, d, subset_inter u (x.nostrict.trans r), j.scale _ _, g⟩}⟩

end DifferentialTopology.Handles.TowerModel

end

end

end OAI
