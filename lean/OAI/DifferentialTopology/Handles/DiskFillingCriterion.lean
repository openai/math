module

public import OAI.DifferentialTopology.Handles.CornerCoordinates

namespace OAI

@[expose] public section

/-! Disk filling criterion for a tower with a prescribed framed attaching circle. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

/-- The framed circle chart maps the inward side of the collar into U. -/
def InwardBoundary (g : FramedCircle) (U : Set complexTwoSpace) : Prop :=
 ∀z∈attachingCircle,∀ᶠx in 𝓝 z,g.chart x∈U ↔ ‖x.1‖<1

/--
The attaching circle bounds a topological disk cut out by an ambient homeomorphism agreeing with
the prescribed smooth boundary germ.
-/
def TowerDiskFilling : Prop :=
 ∀ x : Tower, x.Admissible → x.HasLevels Tower.cappingPattern →
  ∀ U : Set complexTwoSpace, IsOpen U → InwardBoundary x.attachingBoundary U → x.interiorSupport ⊆ U →
   ∃d:complexTwoSpace ≃ₜ complexTwoSpace, SameBoundaryGerm d x.attachingBoundary.chart ∧ MapsTo (diskMap d) (ball 0 1) U

variable {V U : Set complexTwoSpace}
namespace CollaredTower

/-- An inward neighborhood of the tower disjoint from the outer collar. -/
lemma exists_inward_neighborhood {t : CollaredTower V} (o : IsOpen U) (v : U ⊆ V)
    (a : t.tower.support ⊆ U) :
   ∃ N ⊆ U\t.collar.support, IsOpen N ∧ t.tower.interiorSupport ⊆ N ∧ InwardBoundary t.tower.attachingBoundary N := by
 obtain ⟨H, h, c, p⟩ := t.tower.attachingBoundary.diffeoOn.extends_to_open isCompact_attachingCircle
 let R : Set complexTwoSpace := {z|1 ≤‖z.1‖}
 obtain ⟨J, u, l, w⟩ := mem_nhdsSet_iff_exists.mp
   (mem_nhdsSet_iff_forall.mpr t.admissible.boundaryModel)
 obtain ⟨M, x, y, z, k⟩ := exists_open_between_and_isCompact_closure isCompact_attachingCircle
   (u.inter h) (subset_inter l c)

 set F := t.tower.attachingBoundary.chart '' (closure M ∩ R)
 have m : IsClosed F := ((k.inter_right (isClosed_le continuous_const continuous_fst.norm)).image_of_continuousOn
    (p.cont.mono (inter_subset_left.trans (z.trans inter_subset_right)))).isClosed
 refine ⟨_, sdiff_subset, (small_proper t.collar.openComplement o v).sdiff m,?_,?_⟩
 · exact fun q g => ⟨⟨a g.1, (t.occupiesExterior g).2⟩, by
     rintro ⟨r, ⟨i, e⟩, f⟩
     apply g.2
     have b := (w (z i).1).mp (show _ ∈ t.tower.support from f.symm ▸ g.1)
     exact ⟨_, attachingCircle_iff.mpr ⟨antisymm (mem_closedUnitDisk_iff.mp (t.tower.boundaryDomain_sub b.1)) e, b.2⟩, f⟩⟩
 intro g i
 have b : t.tower.attachingBoundary.chart g ∈ U := a (t.tower.inlet_subset (mem_image_of_mem _ i))
 filter_upwards[x.eventually_mem (y i),
     (t.tower.attachingBoundary.diffeoOn.smoothAt _ i).continuousAt.eventually <| o.eventually_mem b,
     (t.collar.boundaryModel.congrNear t.sameBoundary) g i]
   with q g m' n
 have f : t.tower.attachingBoundary.chart q ∈ F ↔ q ∈ R :=
    ⟨fun ⟨_, ⟨k, l⟩, r⟩ =>
        p.injOn (z k).2 (z (subset_closure g)).2 r ▸ l,
     fun j => ⟨_, ⟨subset_closure g, j⟩, rfl⟩⟩
 simp only [Set.mem_sdiff, f, n, m', true_and, R, mem_ofPred_eq, not_le]

 exact ⟨And.right, fun h => ⟨fun w => h.not_ge w.1, h⟩⟩
end CollaredTower

variable {I : Type}[Finite I]
lemma TowerFamily.PairwiseDisjoint.exists_separated_tower_neighborhoods {G : TowerFamily I V}
   (p : G.PairwiseDisjoint) (o : IsOpen V) :
   ∃ N : I → Set complexTwoSpace,
     Pairwise (Disjoint on N) ∧
      ∀ i, IsOpen (N i) ∧ N i ⊆ V ∧ (G i).tower.support ⊆ N i ∧
        ∀ j, i ≠ j → Disjoint (N i) (G j).collar.support := by
 obtain ⟨M, m, a⟩ := Tower.exists_disjoint_neighborhoods o (fun i => (G i).tower.compact_support.isClosed)
    (fun i => (G i).image.trans (G i).support_subset_ambient)
    (fun i j d => (p d).mono (G i).image (G j).image)
 let y i := V ∩ ⋂j ∈ {j|i ≠ j}, V\(G j).collar.support
 refine ⟨fun i => M i ∩ y i,
   fun _ _ n => (a n).mono inter_subset_left inter_subset_left, fun i =>
    ⟨(m i).1.inter (o.inter <| isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
        (G _).collar.openComplement), inter_subset_right.trans inter_subset_left,
     subset_inter (m i).2.1 (subset_inter ((m i).2.1.trans (m i).2.2)
       <|subset_iInter₂ fun j w => subset_sdiff.mpr
          ⟨(m i).2.1.trans (m i).2.2, (p w).mono (G i).image (G j).collarAgreement⟩),?_⟩⟩

 exact fun j d => disjoint_left.mpr fun _ e => (mem_iInter₂.mp e.2.2 j d).2

variable {a : I → Collar V}

theorem AmbientTowerDomain.exists_disk_fillings
   (goal : TowerDiskFilling)
   (p : AmbientTowerDomain a) :
   ∃d:I→ complexTwoSpace ≃ₜ complexTwoSpace,
    (∀ i, SameBoundaryGerm (d i) (a i).boundary.chart ∧
       MapsTo (diskMap (d i)) (ball 0 1) (V \ collarUnion a)) ∧
     Pairwise (Disjoint on fun i => diskMap (d i) '' ball (0 : ℂ) 1) := by
 obtain ⟨G, s, w, h⟩ := p.exists_tower_family Tower.cappingPattern
 obtain ⟨U, q, r⟩ := w.exists_separated_tower_neighborhoods p.openDomain
 choose N e o u b using fun i =>
    CollaredTower.exists_inward_neighborhood (r i).1 (r i).2.1 (r i).2.2.1
 choose d t g using fun i =>
    goal _ (G i).admissible (h i) _ (o i) (b i) (u i)

 have l i : N i ⊆ U i := (e i).trans sdiff_subset
 refine ⟨d, fun i => ⟨(t i).trans (s i ▸ (G i).sameBoundary), (g i).mono_right ?_⟩,
   fun i j n => (q n).mono ((g _).image_subset.trans (l i)) ((g _).image_subset.trans (l j))⟩
 apply subset_sdiff.mpr
 refine ⟨(l i).trans (r i).2.1, disjoint_iUnion_right.mpr fun j =>?_⟩
 rw [←s j]
 by_cases v : i = j
 · subst j; exact (subset_sdiff.mp (e i)).2
 exact ((r i).2.2.2 _ v).mono_left (l i)
end DifferentialTopology.Handles

end

end

end OAI
