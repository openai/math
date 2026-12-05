module

public import OAI.GeometricTopology.TorusSubdivision.BeltCoordinates

namespace OAI

@[expose] public section

namespace GeometricTopology.TorusSubdivision
open Function Set Topology TopologicalSpace Metric Filter _root_.OAI.GeometricTopology.Shrinking InvarianceOfDomain
open scoped TorusSubdivision InvarianceOfDomain.Point OnePoint
set_option autoImplicit false
noncomputable section

@[ext] structure HeightInterval where
  a : ℝ
  z : ℝ
  lt_end : a<z

namespace HeightInterval
variable (p q : HeightInterval)
abbrev closedInterval := Icc p.a p.z
abbrev openInterval := Ioo p.a p.z
lemma interior_interval : interior p.closedInterval = p.openInterval := interior_Icc
lemma low : p.a ∈ p.closedInterval := ⟨le_rfl, p.lt_end.le⟩
lemma high : p.z ∈ p.closedInterval := ⟨p.lt_end.le, le_rfl⟩
lemma connected_interval : IsConnected p.closedInterval := isConnected_Icc p.lt_end.le
abbrev length := p.z-p.a
lemma pos : 0<p.length := sub_pos.mpr p.lt_end

/-- schedule middle gap *near* the middle; all next-level choices still free -/
structure Subinterval (p : HeightInterval) where
  q : HeightInterval
  lo : p.a<q.a
  hi : q.z<p.z
  left_length_lt : q.a-p.a < (3/4)*p.length
  right_length_lt : p.z-q.z < (3/4)*p.length

namespace Subinterval
variable {p : HeightInterval} (k : p.Subinterval)
def leftInterval : HeightInterval := ⟨_, _, k.lo⟩
def rightInterval : HeightInterval := ⟨_, _, k.hi⟩

@[simp] lemma leftInterval_lo : k.leftInterval.a = p.a := rfl
@[simp] lemma leftInterval_hi : k.leftInterval.z = k.q.a := rfl
@[simp] lemma rightInterval_lo : k.rightInterval.a = k.q.z := rfl
@[simp] lemma rightInterval_hi : k.rightInterval.z = p.z := rfl

lemma diff_eq_openInterval : p.closedInterval \
    (k.leftInterval.closedInterval ∪ k.rightInterval.closedInterval) = k.q.openInterval := by
  have x := k.lo; have z := k.hi
  ext y; simp; grind
lemma disjoint_intervals :
    Disjoint k.leftInterval.closedInterval k.rightInterval.closedInterval :=
    disjoint_left.mpr fun _x t u =>
  not_le_of_gt k.q.lt_end (u.1.trans t.2)
lemma intervals_subset : k.leftInterval.closedInterval ∪ k.rightInterval.closedInterval ⊆ p.closedInterval := union_subset
  (Icc_subset_Icc le_rfl (k.q.lt_end.le.trans k.hi.le)) (Icc_subset_Icc (k.lo.le.trans k.q.lt_end.le) le_rfl)
lemma open_right : k.q.openInterval = interior (k.q.closedInterval) := k.q.interior_interval.symm
end Subinterval
end HeightInterval

/-- Either just a polishing extension, or leave a middle gap. Typically root has no split. -/
abbrev IntervalSubdivision (p : HeightInterval) := Option p.Subinterval

namespace IntervalSubdivision
variable {p : HeightInterval}
def intervals (s : IntervalSubdivision p) := match s with
| none => {p}
| some v => ({v.leftInterval, v.rightInterval} : Set HeightInterval)

def heightUnion (s : IntervalSubdivision p) := ⋃ i ∈ s.intervals, i.closedInterval

theorem disjoint (s : IntervalSubdivision p) :
    s.intervals.PairwiseDisjoint HeightInterval.closedInterval := by
  intro i x j y t; cases s with
  | none => exact False.elim (t ((mem_singleton_iff.mp x).trans (mem_singleton_iff.mp y).symm))
  | some s =>
    rcases x with h|h <;> rcases y with u|u <;> simp_all only [mem_singleton_iff] <;> subst i <;> subst j
    all_goals first | contradiction | exact s.disjoint_intervals | exact s.disjoint_intervals.symm

theorem finite (s : IntervalSubdivision p) :
    s.intervals.Finite := by cases s <;> simp [IntervalSubdivision.intervals]
@[simp] lemma when_some (v : p.Subinterval) : heightUnion (some v) = v.leftInterval.closedInterval ∪ v.rightInterval.closedInterval := by
  rw [heightUnion, intervals, biUnion_insert, biUnion_singleton]
@[simp] lemma when_none : heightUnion (p := p) none = p.closedInterval := by rw [heightUnion, intervals, biUnion_singleton]
lemma intervals_subset (s : IntervalSubdivision p) : s.heightUnion ⊆ p.closedInterval := by
  cases s
  · rw [when_none]
  rw [when_some]; apply HeightInterval.Subinterval.intervals_subset
lemma run_closed (s : IntervalSubdivision p) : IsClosed s.heightUnion :=
    s.finite.isClosed_biUnion (fun _ _ => isClosed_Icc)
end IntervalSubdivision

namespace TorusChart
variable (c d : TorusChart)

abbrev map (r : BandSpace) : CompactifiedSpace := bandEmbedding (c.e r.1, r.2)

theorem isOpenEmbedding_map : IsOpenEmbedding c.map :=
    isOpenEmbedding_bandEmbedding.comp (c.embeds.prodMap (IsOpenEmbedding.id (X := ℝ)))

abbrev region (A : Set ℝ) := c.map '' (solid ×ˢ A)
abbrev boundaryBand (A : Set ℝ) := c.map '' (boundaryTorus ×ˢ A)

lemma region_eq (A : Set ℝ) : c.region A = bandEmbedding '' (c.solidImage ×ˢ A) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, h, rfl⟩; exact ⟨(c.e z.1, z.2), ⟨mem_image_of_mem _ h.1, h.2⟩, rfl⟩
  rintro _ ⟨⟨b, t⟩, ⟨⟨a, v, u⟩, h⟩, rfl⟩; obtain rfl : c.e a = b := u; exact ⟨(a, t), ⟨v, h⟩, rfl⟩
lemma then_region (A) : (c.compose d).region A = c.map '' (d.solidImage ×ˢ A) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, h, rfl⟩; exact ⟨(d.e z.1, z.2), ⟨mem_image_of_mem _ h.1, h.2⟩, rfl⟩
  rintro _ ⟨⟨b, t⟩, ⟨⟨a, v, u⟩, h⟩, rfl⟩; obtain rfl : d.e a = b := u; exact ⟨(a, t), ⟨v, h⟩, rfl⟩
lemma then_lip (A) : (c.compose d).boundaryBand A = c.map '' (d.boundaryImage ×ˢ A) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, h, rfl⟩; exact ⟨(d.e z.1, z.2), ⟨mem_image_of_mem _ h.1, h.2⟩, rfl⟩
  rintro _ ⟨⟨b, t⟩, ⟨⟨a, v, u⟩, h⟩, rfl⟩; obtain rfl : d.e a = b := u; exact ⟨(a, t), ⟨v, h⟩, rfl⟩
variable {A B : Set ℝ}

lemma lip_sub : c.boundaryBand A ⊆ c.region A := image_mono (prod_mono_left boundaryTorus_sub)
lemma lip_mono (h : A ⊆ B) : c.boundaryBand A ⊆ c.boundaryBand B := image_mono (prod_mono_right h)
lemma region_mono (h : A ⊆ B) : c.region A ⊆ c.region B := image_mono (prod_mono_right h)

lemma compact_region (h : IsCompact A) : IsCompact (c.region A) :=
    (solid_compact.prod h).image c.isOpenEmbedding_map.continuous
lemma compact_lip (h : IsCompact A) : IsCompact (c.boundaryBand A) :=
    (boundaryTorus_compact.prod h).image c.isOpenEmbedding_map.continuous
lemma nested_region (h : d.solidImage ⊆ solid) : (c.compose d).region A ⊆ c.region A := by
  rw [then_region]; exact image_mono (prod_mono_left h)
lemma child_disjoint_boundary (v : d.solidImage ⊆ interior solid) : Disjoint
    ((c.compose d).region A) (c.boundaryBand B) := by
  rw [then_region]; apply disjoint_image_of_injective c.isOpenEmbedding_map.injective
  refine disjoint_left.mpr (fun x h k => ?_)
  exact (subset_of_eq boundaryTorus_ring.symm k.1).2 (v h.1)
lemma disjoint_children {e : TorusChart} (h : Disjoint d.solidImage e.solidImage) :
    Disjoint ((c.compose d).region A) ((c.compose e).region B) := by
  rw [then_region, then_region]; exact disjoint_image_of_injective c.isOpenEmbedding_map.injective
    (disjoint_left.mpr (fun x v b => disjoint_left.mp h v.1 b.1))
lemma disjoint_of_disjoint_heights (h : Disjoint A B) : Disjoint (c.region A) (c.region B) :=
    disjoint_image_of_injective c.isOpenEmbedding_map.injective
    (disjoint_left.mpr (fun _x v b => disjoint_left.mp h v.2 b.2))
end TorusChart

variable {ι : Type} [Finite ι]

structure DisjointTori (ι : Type) where
  charts : ι → TorusChart
  inside (i) : (charts i).solidImage ⊆ interior solid
  disjoint : Pairwise (Disjoint on TorusChart.solidImage ∘ charts)

namespace DisjointTori
variable (p : DisjointTori ι)
def drilledTorus := solid \ ⋃ i, interior (p.charts i).solidImage
omit [Finite ι] in
lemma floor_sub : p.drilledTorus ⊆ solid := sdiff_subset

lemma floor_con : IsConnected p.drilledTorus := by
  simpa [drilledTorus] using TorusChart.connected_drilled p.disjoint (fun i => (p.inside i).trans interior_subset) univ finite_univ
omit [Finite ι] in
lemma floor_compact : IsCompact p.drilledTorus :=
    solid_compact.inter_right (isOpen_iUnion (fun _ => isOpen_interior)).isClosed_compl
omit [Finite ι] in
lemma boundaryTorus_floor : boundaryTorus ⊆ p.drilledTorus := by
  rw [← boundaryTorus_ring]
  intro x h; refine ⟨h.1, fun u =>?_⟩; obtain ⟨i, t⟩ := mem_iUnion.mp u; exact h.2 (p.inside _ (interior_subset t))

omit [Finite ι] in
lemma inter_drilled (i) : p.drilledTorus ∩ (p.charts i).solidImage = (p.charts i).boundaryImage := by
  rw [← TorusChart.frontier_solidImage]; ext x; constructor
  · rintro ⟨⟨k, v⟩, d⟩; exact ⟨subset_closure d, fun a => v (mem_iUnion.mpr ⟨i, a⟩)⟩
  intro d; have h := (p.charts i).solidImage_compact.isClosed.frontier_subset d
  refine ⟨⟨interior_subset (p.inside _ h), fun k =>?_⟩, h⟩
  obtain ⟨j, u⟩ := mem_iUnion.mp k
  by_cases s : i = j; subst j; exact d.2 u
  exact disjoint_left.mp (p.disjoint s) h (interior_subset u)
omit [Finite ι] in
lemma boundary_subset_drilled (i) : (p.charts i).boundaryImage ⊆ p.drilledTorus :=
    (subset_of_eq (p.inter_drilled i).symm).trans inter_subset_left
end DisjointTori
end
end GeometricTopology.TorusSubdivision

end

end OAI
