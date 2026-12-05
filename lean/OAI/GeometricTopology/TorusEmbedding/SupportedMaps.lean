module

public import OAI.GeometricTopology.TorusEmbedding.SimultaneousReplacement

namespace OAI

@[expose] public section

namespace GeometricTopology.TorusEmbedding
open Set Function Metric Filter Topology TopologicalSpace SmoothEmbedding InvarianceOfDomain TorusSubdivision Point EmbeddedArc _root_.OAI.GeometricTopology.Shrinking
open scoped TorusSubdivision InvarianceOfDomain.Point
set_option autoImplicit false
noncomputable section
variable {K U V : Set ComplexPlanePair} {p : TorusParametrization} {H : InvariantCondition} {I T : HeightInterval} {δ : ℝ}
  {a : RadiusProfile I} {b : RadiusProfile T} {k : TorusSubdivision.IntervalSubdivision I}

namespace DisjointReplacements
variable (q : DisjointReplacements k p U H δ a)
abbrev ChildIndex := Σ i : k.intervals, (q.replacement i).Index
instance finite_subintervals : Finite ↥k.intervals := k.finite
instance : Finite q.ChildIndex :=
    inferInstanceAs (Finite (Σ i : k.intervals, (q.replacement i).Index))

abbrev childCore (i : q.ChildIndex) := (q.replacement i.1).supports i.2
abbrev childMap (i : q.ChildIndex) := (q.replacement i.1).child i.2
abbrev patch (i : k.intervals) := (q.replacement i).K
def SupportedMotions (_q : DisjointReplacements k p U H δ a) :=
    {r : SmoothHomeomorph ComplexPlanePair // r.SupportedIn U}

theorem apart_anchor (i j : q.ChildIndex) (h : i ≠ j) : Disjoint (q.childCore i) (q.childCore j) := by
 rcases i with ⟨i, x⟩; rcases j with ⟨j, y⟩
 by_cases l : i = j
 · subst j; apply (q.replacement i).disjoint_supports; rintro rfl; contradiction
 exact (q.disjoint l).mono ((subset_iUnion (q.replacement i).supports x).trans subset_union_right)
   ((subset_iUnion (q.replacement j).supports y).trans subset_union_right)

structure SupportedMotions.DisjointBallSupports (d : SupportedMotions q) where
 regions (i : q.ChildIndex) : Set ComplexPlanePair
 bank i : SupportedEmbedding H ((q.childMap i).composeMotion d.val) (regions i)
 low i : Disjoint (d.val '' q.patch i.1) (interior (regions i))
 upper i j : i.1 ≠ j → Disjoint (regions i) (d.val '' q.patch j)
 center : q.ChildIndex → ComplexPlanePair
 radius (i : q.ChildIndex) : ℝ
 pos i : 0<radius i
 bin i : closedBall (center i) (radius i) ⊆ U
 width i : HasSmallImage δ compactify (closedBall (center i) (radius i))
 service i : regions i ⊆ ball (center i) (radius i)
 disjoint : Pairwise (Disjoint on fun i => closedBall (center i) (radius i))

lemma exists_disjointEnclosures (v : 0<δ) (h : IsOpen U) : ∃ d : SupportedMotions q, Nonempty
    (SupportedMotions.DisjointBallSupports q d) := by
 classical
 let f (i : q.ChildIndex) := ((q.replacement _).supported i.2)
 obtain ⟨O, H, W, m⟩ := EmbeddedArc.exists_disjoint_neighborhoods (fun i j h => q.apart_anchor i j h) (fun i => (f i).movable.compact)
 let V i := O i ∩ U; have KU i : q.childCore i ⊆ V i := subset_inter (m i) (f i).movable.inside
 have a (i) : IsOpen (V i) := (H i).inter h
 obtain ⟨w, H, S⟩ := EmbeddedArc.exists_simultaneous_motion (p := q.childCore) (O := V) (fun i => (f i).movable) a h (fun i => inter_subset_right) KU
    (fun i j t => Disjoint.mono inter_subset_left inter_subset_left (W t)) (by simp [ComplexPlanePair])
 choose r u Y g using show ∀ i : q.ChildIndex, ∃ r : ℝ, 0<r ∧ closedBall (w i) r ⊆ V i ∧ HasSmallImage δ compactify (closedBall (w i) r) from fun i => by
   obtain ⟨r, u, m⟩ := Metric.mem_nhds_iff.mp (inter_mem ((a i).mem_nhds (H i))
     (isOpenEmbedding_compactify.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (compactify (w i)) (half_pos v))))
   have k : closedBall (w i) (r/2) ⊆ ball (w i) r := closedBall_subset_ball (half_lt_self u)
   refine ⟨r/2, half_pos u, k.trans (m.trans inter_subset_left), fun x y w' h' =>?_⟩

   exact lt_of_le_of_lt (dist_triangle_right _ _ (compactify (w i))) (show dist (compactify x) _+ _ < δ from by
     have a : dist (compactify x) (compactify (w i))< δ/2 := (m (k y)).2
     have B : dist (compactify w') (compactify (w i))< δ/2 := (m (k h')).2; linarith)
 obtain ⟨d0, h0, L0⟩ := S (fun i => ball (w i) (r i)) (fun i => isOpen_ball) (fun i => mem_ball_self (u _))
 let d : SupportedMotions q := ⟨d0, h0⟩
 let D (i : q.ChildIndex) := ball (w i) (r i) \ ⋃ j ∈ ({i.1}ᶜ : Set ↥k.intervals), d.val '' q.patch j

 have v i : d.val '' q.childCore i ⊆ D i := by
   intro x v; refine ⟨image_subset_iff.mpr (L0 i) v, fun m =>?_⟩
   obtain ⟨j, g, m⟩ := mem_iUnion₂.mp m
   exact disjoint_left.mp (disjoint_image_of_injective d.val.homeomorph.injective (show Disjoint (q.childCore i) (q.patch j) from
     (q.disjoint (Ne.symm (show j ≠ _ from g))).mono ((subset_iUnion (q.replacement i.1).supports i.2).trans subset_union_right) subset_union_left)) v m
 choose A z p w using fun i : q.ChildIndex => ((f i).image d.val (V := U) (fun x o => (d.prop.mem_iff x).2 o)).exists_embedding
    _ (isOpen_ball.sdiff ((toFinite _).isClosed_biUnion (fun j _ => (((q.replacement j).patch.identification.ran_compact).image d.val.homeomorph.continuous).isClosed))) (v i)

 refine ⟨d, ⟨⟨A, p, fun i => (w i).symm, fun i j a => disjoint_left.mpr ?_, _, r, u, fun i => (Y i).trans inter_subset_right, g,
     fun i => (z i).trans sdiff_subset, fun i j h => Disjoint.mono ((Y i).trans inter_subset_left) ((Y j).trans inter_subset_left) (W h) ⟩⟩⟩
 exact fun x t u => (z i t).2 (mem_iUnion₂.mpr ⟨j, a.symm, u⟩)
end DisjointReplacements
end
end GeometricTopology.TorusEmbedding

end

end OAI
