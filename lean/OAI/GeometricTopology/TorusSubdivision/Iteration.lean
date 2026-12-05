module

public import OAI.GeometricTopology.TorusSubdivision.Children

namespace OAI

@[expose] public section
namespace GeometricTopology.TorusSubdivision
open Function Set Topology TopologicalSpace Metric Filter _root_.OAI.GeometricTopology.Shrinking NestedDecomposition InvarianceOfDomain
open scoped TorusSubdivision InvarianceOfDomain.Point OnePoint
set_option autoImplicit false
noncomputable section

namespace SubdivisionStage
variable {f : AttachingRegion → Prop} (p : SubdivisionStage f)
abbrev remainingBands := ⋃ i, (p.cells i).remainder
abbrev allBands := ⋃ i, (p.cells i).wholeBand
abbrev regionInteriors := ⋃ i, interior (p.cells i).region.carrier
abbrev domainBand (i : p.Index) := (p.cells i).chart.solidImage ×ˢ (p.cells i).I.closedInterval
def HasSubdivision := ∀ i, (p.cells i).subdivision ≠ none

structure Refinement (p q : SubdivisionStage f) (L : q.Index → p.Index) (ε : ℝ) : Prop where
  extends_graph : q.identification.Enlarges p.identification
  collapse_mono : p.collapseSets ⊆ q.collapseSets
  split : q.HasSubdivision
  bands_nested (v : q.Index) : (q.cells v).wholeBand ⊆ (p.cells (L v)).remainder
  balls_nested (v : q.Index) : (q.cells v).ball ⊆ interior (p.cells (L v)).region.carrier
  graph_subset : q.identification.graph ⊆ p.identification.graph ∪ ⋃ i, (p.cells i).wholeBand ×ˢ (p.cells i).region.carrier
  disjoint_old (u : q.Index) : Disjoint p.modelSet (q.cells u).wholeBand
  new_region : q.ambientSet \ p.ambientSet ⊆ p.regionInteriors
  new_collapseSet (g : Set CompactifiedSpace) : g ∈ q.collapseSets \ p.collapseSets → ∃ i, g ⊆ (p.cells i).remainder
  mesh (i) : HasSmallImage ε id (q.cells i).chart.solidImage ∧ HasSmallImage ε id (q.cells i).ball
  height_bound (i) : p.HasSubdivision → (q.cells i).I.length ≤ (3/4)*(p.cells (L i)).I.length
  band_subset (i : q.Index) : q.domainBand i ⊆ p.domainBand (L i)
end SubdivisionStage

namespace BandIndex
variable {f : AttachingRegion → Prop} {p : SubdivisionStage f} (i : BandIndex p)
lemma length_bound (v : p.HasSubdivision) : i.interval.length ≤ (3/4)* i.cell.I.length := by
  obtain ⟨k, q⟩ := i; let p' := p.cells k
  obtain ⟨a, b⟩ : ∃ b : p'.I.Subinterval, p'.subdivision = some b := Option.ne_none_iff_exists'.1 (v k)
  have t : q.val ∈ IntervalSubdivision.intervals (some a) := b ▸ q.prop
  change q.val.length ≤ _
  rcases t with g|g
  · exact (show q.val = a.leftInterval from g).symm ▸ a.left_length_lt.le
  exact (show q.val = a.rightInterval from g).symm ▸ a.right_length_lt.le
end BandIndex

namespace SimultaneousRefinement
variable {f : AttachingRegion → Prop} {p : SubdivisionStage f} {δ : p.Index → ℝ} (g : SimultaneousRefinement p δ)
omit g in
lemma bound_hop (p d : TorusChart) (t : d.solidImage ⊆ solid) :
    (p.compose d).solidImage ⊆ p.solidImage := by
  unfold TorusChart.solidImage TorusChart.compose; rw [image_comp]; exact image_mono t

lemma map_knot (x) (h : x ∈ g.gluedGraph.graph) : x ∈ p.identification.graph ∨ ∃ i,
    (g.pluggedBand i).boundaryGraph.rel x.1 x.2 :=
  h.elim Or.inl (fun b => Or.inr ((g.link_r ..).1 b))

-- eventually choose growth forcing this bound
lemma refines (ε) (k : ∀ i, δ i ≤ ε) (v : ∀ i, ∀ x ∈ solid, ∀ y ∈ solid, dist x y<δ i →
    dist ((p.cells i).chart.e x) ((p.cells i).chart.e y) < ε) :
    p.Refinement g.childCells (fun (t : g.ChildIndex) => t.1.1) ε := by
  refine {
    extends_graph := g.enlarges
    split := fun i a => ?_
    collapse_mono := subset_union_left
    bands_nested := fun i => (g.band_subset i).trans (BandIndex.subset_remainder (i : g.ChildIndex).1)
    balls_nested := fun i => g.mass_sub i
    new_region := ?_
    disjoint_old := fun i => (g.clears_model i).symm
    new_collapseSet := ?_
    mesh := ?_
    band_subset := ?_
    height_bound := fun i t => (i : g.ChildIndex).1.length_bound t
    graph_subset := ?_ }
  · cases a
  · intro x v; obtain v|⟨z, t⟩ := g.map_knot x v; exact Or.inl v
    let k := g.pluggedBand z; exact Or.inr (mem_iUnion.mpr ⟨z.1, SubdivisionCell.remainder_subset (z.subset_remainder (k.face_subset_band (k.boundaryGraph.mem_source t))), k.perforatedBand.patch_subset (k.boundaryGraph.mem_target t)⟩)
  · rintro x ⟨v, q⟩; obtain ⟨i, t⟩ := mem_iUnion.mp ((show x ∈ p.ambientSet ∨ _ from v).resolve_left q)
    -- points of mother rim already known. attachment there
    apply mem_iUnion.mpr; refine ⟨i.1,?_⟩; by_contra e
    obtain ⟨x, t', k, w, rfl⟩ := (g.pluggedBand i).perforatedBand.frontier_subset ⟨t, e⟩
    exact q (p.identification.mem_target ((p.compatible _).boundary_match x t' k _))
  · intro b c; obtain ⟨u, rfl⟩ := (show b ∈ p.collapseSets ∪ range g.plugImage from c.1).resolve_left c.2; exact ⟨u.1.1, (g.plug_subset_band u).trans u.1.subset_remainder⟩
  · intro i; change HasSmallImage ε _ (g.childCell i).chart.solidImage ∧ HasSmallImage ε _ _
    let t : g.ChildIndex := i
    refine ⟨?_, fun x b y c => ((g.refinement t.1.1).small_balls t.1.2 t.2 x b y c).trans_le (k t.1.1)⟩
    rintro _ ⟨x, b, rfl⟩ _ ⟨y, c, rfl⟩
    let p := (g.pluggedBand t.1).perforatedBand
    have i : (p.tori.charts t.2).e x ∈ (p.tori.charts t.2).solidImage := mem_image_of_mem _ b
    have u : (p.tori.charts t.2).e y ∈ (p.tori.charts t.2).solidImage := mem_image_of_mem _ c
    exact v t.1.1 _ (interior_subset (p.tori.inside t.2 i)) _ (interior_subset (p.tori.inside t.2 u)) ((g.refinement t.1.1).small_tori t.1.2 t.2 _ i _ u)
  · intro i; let t : g.ChildIndex := i
    exact prod_mono (bound_hop _ _ ((g.pluggedBand t.1).perforatedBand.tori.inside t.2 |>.trans interior_subset))
      (t.1.subset_heightUnion.trans t.1.cell.subdivision.intervals_subset)
end SimultaneousRefinement
namespace SubdivisionStage
variable {f : AttachingRegion → Prop} (H : Refinable f) (p : SubdivisionStage f)
include H
theorem exists_refinement (ε) (d : 0<ε) : ∃ (q : SubdivisionStage f)
    (L : q.Index → p.Index), p.Refinement q L ε := by
  choose δ m v using fun i => Metric.uniformContinuousOn_iff.mp (solid_compact.uniformContinuousOn_of_continuous
    (p.cells i).chart.embeds.continuous.continuousOn) ε d
  let a i := min (δ i) ε
  let r : SimultaneousRefinement p a := ⟨fun i => Classical.choice (H _ (p.refinable i) _ _ _ _ (lt_min (m i) d))⟩
  refine ⟨r.childCells, _, r.refines _ (fun i => min_le_right ..) (fun i x t y h p => v i x t y h (p.trans_le (min_le_left ..)))⟩
end SubdivisionStage
end
end GeometricTopology.TorusSubdivision

end

end OAI
