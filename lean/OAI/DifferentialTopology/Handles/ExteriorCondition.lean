module

public import OAI.DifferentialTopology.Handles.TerminalDisks
public import OAI.DifferentialTopology.Handles.ExtendFamily

/-! The exterior condition for capping a family of towers away from an obstacle. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {U V Y T : Set complexTwoSpace}

/-- Trivial boundary transport in V implies trivial boundary transport in U for circles in U. -/
structure LiftsMeridians (U V : Set complexTwoSpace) : Prop where
 subset : U ⊆ V
 transport :∀ f, ContinuousInto f U → TrivialBoundaryTransport V f → TrivialBoundaryTransport U f
lemma LiftsMeridians.after (a : LiftsMeridians U T) (b : LiftsMeridians T V) : LiftsMeridians U V :=
 ⟨a.subset.trans b.subset, fun f m t => a.transport f m (b.transport f (m.mono a.subset) t)⟩

variable {z : FramedCircle}

lemma FramedCircle.close_fill
   (a : HasBoundaryModel z (V\U))
   (o : IsOpen U) (w : IsOpen V) (p : LiftsMeridians U V)
   (f : TrivialBoundaryTransport V z.circle) :
   ∃ d, SameBoundaryGerm d z.chart ∧ FramedDisk d U := by
 have g : z.support ⊆ V := by rw[FramedCircle.image_eq_range_circle]; exact range_subset_iff.mpr f.mapsInto
 obtain ⟨r, ⟨⟨⟨x, b⟩, c⟩, y⟩, i⟩ :=
   ((((eventually_gt_nhds (zero_lt_one' ℝ)).and a.close).and z.diffeoOn_close |>.and
     (z.open_close (w.mem_nhdsSet.mpr g))).filter_mono
      (nhdsWithin_le_nhds (s := Iio 1))|>.and self_mem_nhdsWithin).exists
 let l := homotopic_scaledCircles (convex_Icc r 1) ⟨le_rfl, i.le⟩ ⟨i.le, le_rfl⟩
       (fun y m t => scaledCircle_zeroSlice m (x.le.trans m.1) t)
 have u : TrivialBoundaryTransport V (z.chart ∘ scaledCircle r) := TrivialBoundaryTransport.of_homotopic ((l.join c.cont y)) <| by rw [scaledCircle_one]; exact f

 have h (a) (e : a ∈ closedUnitAnnulus r) (m :‖a‖<1) : diskMap z.chart a ∈ U :=
   not_not.mp fun t => b _ e m ⟨y (show (a, 0) ∈ zeroSlice _ from ⟨e, rfl⟩), t⟩
 have v : TrivialBoundaryTransport U (z.chart ∘ scaledCircle r) := p.transport _
    ⟨u.continuous, fun t => by
       apply h
       · exact (scaledCircle_zeroSlice ⟨le_rfl, i.le⟩ x.le t).1
       simp [abs_of_pos x, i, circleInPlane]⟩ u
 obtain ⟨d, q, t⟩ := framedDisk_fill o x i.le c z.nullFrameLoop h v
 exact ⟨d, (t.filter_mono (nhdsSet_mono (zeroSlice_unitCircleSet ▸ zeroSlice_mono (unitCircleSet_closedAnnulus i.le)))).symm, q⟩

namespace TowerFamily
variable {I : Type} {G : TowerFamily I V}

structure ExteriorCondition (G : TowerFamily I V) (Y : Set complexTwoSpace) : Prop where
  disjoint : G.PairwiseDisjoint
  openExterior : IsOpen (V\Y)
  avoidsObstacles : Disjoint G.support Y
  inessential : HasInessentialNeighborhoods V G.support
  liftsTransport : LiftsMeridians ((V\Y)\G.support) V

variable [Finite I]
lemma ExteriorCondition.exists_diskFamily_disjoint
   (t : ExteriorCondition G Y) (o : IsOpen V) :
   ∃ d, G.TerminalDisks d ∧ Disjoint (G.cappedSupport d) Y := by
 let U := (V\Y)\G.support
 have e : IsOpen U := by
   change IsOpen ((V\Y)\_)
   rw[show (V\Y)\G.support = (V\Y) ∩ (V\G.support) by grind]
   exact t.openExterior.inter <| G.proper o

 obtain ⟨d, m, h⟩ := t.disjoint.complete (U := U)
    (sdiff_subset_sdiff_left sdiff_subset) e (fun i =>
       FramedCircle.close_fill (V := V) (by
         have a : HasBoundaryModel (G.terminalBoundary i) Y := HasBoundaryModel.of_avoiding_neighborhoods fun _ u => mem_of_superset
           (t.openExterior.mem_nhds ⟨G.support_subset_ambient (G.outlet_subset i u), disjoint_left.mp t.avoidsObstacles (G.outlet_subset i u)⟩)
              fun _ q => q.2
         exact (a.union (t.disjoint.hasBoundaryModel i)).mono (by unfold U; grind)) e o t.liftsTransport
         (t.inessential.trivialBoundaryTransport ⟨FramedCircle.continuous_circle _, fun x => G.outlet_subset _ (FramedCircle.circle_mem_image _ x)⟩))
 refine ⟨_, m, disjoint_union_left.mpr ⟨t.avoidsObstacles, disjoint_left.mpr ?_⟩⟩
 rintro _ ⟨p, u, rfl⟩
 rcases (mem_closedUnitDisk_iff.mp u.2).eq_or_lt with x|x
 · exact disjoint_left.mp t.avoidsObstacles <| G.outlet_subset _ <| m.rim x
 exact (h _ u x).1.2

end TowerFamily

end DifferentialTopology.Handles

end

end

end OAI
