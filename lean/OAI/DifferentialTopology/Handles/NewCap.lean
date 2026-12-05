module

public import OAI.DifferentialTopology.Handles.PuncturedSquares
public import OAI.DifferentialTopology.Handles.ExtendCore

/-! Constructing framed caps from a tower of prescribed depth. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {V U R : Set complexTwoSpace}
namespace Tower
variable {x : Tower} {l k : List StageType}

lemma not_leaf_of_depth (h : x.HasLevels l) (v : l ≠[]) :¬x.IsTerminal := by
   intro w
   have i := eq_leaf_of_depth_nil w
   have j := congr_arg (fun x => x.HasLevels l) i
   exact v (depth_leaf_iff.mp (Eq.mp j h))

lemma Admissible.exists_framedDisk (h : x.Admissible)
   (g : x.HasLevels l) (m : StageType.partiallyCapped ∈ l)
   (e : x.interiorSupport ⊆ U) (o : IsOpen U) :
   ∃ d, SameBoundaryGerm d x.attachingBoundary.chart ∧ FramedDisk d U := by
 obtain ⟨r, ⟨y, j, t, a⟩, v⟩ :=
    ((h.trim (not_leaf_of_depth g (by intro u; simp [u] at m))
      SameBoundaryGerm.refl).and self_mem_nhdsWithin).exists
 have w : TrivialBoundaryTransport U (x.attachingBoundary.chart ∘ scaledCircle r) :=
    congr_arg (TrivialBoundaryTransport U) t.finalBoundary.circleParam_eq ▸ j.bounded m (a _ g) ((t.enters v).trans e)
 have p :∀ z ∈ closedUnitAnnulus r,‖z‖<1 → diskMap x.attachingBoundary.chart z ∈ U := by
    intro z i b; apply e
    rw[t.interiorSupport_chart]
    exact Or.inr ⟨(z, 0), ⟨⟨i, rfl⟩, fun l => b.ne (attachingCircle_iff.mp l).1⟩, rfl⟩
 obtain ⟨d, u, f⟩ := framedDisk_fill o t.pos t.le_one t.diffeoOn x.attachingBoundary.nullFrameLoop p w
 exact ⟨_, f.symm.filter_mono (nhdsSet_mono (zeroSlice_unitCircleSet ▸ zeroSlice_mono (unitCircleSet_closedAnnulus t.le_one))), u⟩

/-- Truncating before a partially capped stage gives an inessential neighborhood. -/
lemma Admissible.inessentialNeighborhood_truncate
   (t : x.Admissible) (g : x.HasLevels (l++k))
   (e : StageType.partiallyCapped ∈ k)
   (o : IsOpen V) (v : x.support ⊆ V) :
   ∃ y : Tower, y.Admissible ∧ SameBoundaryGerm y.attachingBoundary.chart x.attachingBoundary.chart ∧ y.HasLevels l ∧
      y.support ⊆ x.support ∧ y.interiorSupport ⊆ x.interiorSupport ∧ HasInessentialNeighborhood V y.support := by
 obtain ⟨y, a, d, r, u, rfl⟩ := split_hasLevels g
 have p := r.pack t
 exact ⟨_, p.rootAdmissible, r.entrance.symm, d, r.subset_graft,
      sdiff_subset_sdiff r.subset_graft (le_of_eq r.entrance.framedCircle_image_eq),
      p.rootAdmissible.inessentialNeighborhood o (r.subset_graft.trans v) <| fun i => (r i).circle_eq ▸
        (p.admissible i).bounded e (u i) ((r.next _).trans v)⟩
end Tower

namespace CollaredTower
variable {x : CollaredTower V} {l k : List StageType}

def singletonFamily (x : CollaredTower V) : TowerFamily Unit V := fun _ => x
@[simp] lemma at_singletonFamily (x : CollaredTower V) (i) : x.singletonFamily i = x := rfl
@[simp] lemma singletonFamily_w (x : CollaredTower V) : x.singletonFamily.support = x.support := by simp [TowerFamily.support, iUnion_const]
lemma apart_singletonFamily (x : CollaredTower V) : x.singletonFamily.PairwiseDisjoint := fun _ _ n => (n (Subsingleton.elim ..)).elim
lemma trivialBoundaryTransport
   (g : x.tower.HasLevels l)
   (e : StageType.partiallyCapped ∈ l)
   (u : x.support ⊆ U) :
   TrivialBoundaryTransport U x.collar.boundary.circle := by
 rw[←x.sameBoundary.circle_eq]
 exact x.admissible.bounded e g (x.image.trans u)

lemma inessentialNeighborhood_truncate
   (g : x.tower.HasLevels (l++k))
   (e : StageType.partiallyCapped ∈ k)
   (o : IsOpen V) :
   ∃ y : CollaredTower V, y.collar = x.collar ∧ y.support ⊆ x.support ∧ y.tower.HasLevels l ∧ HasInessentialNeighborhood V y.tower.support := by
 obtain ⟨z, b, m, h, w, s, u⟩ := x.admissible.inessentialNeighborhood_truncate g e o (x.image.trans x.support_subset_ambient)
 exact ⟨⟨_, _, b, m.trans x.sameBoundary, s.trans x.occupiesExterior⟩, rfl,
    union_subset_union Subset.rfl w, h, u⟩

lemma exists_diskFamily
   {u : Tower} {a : u.Terminal → Tower}
   (g : x.tower = u.extend a)
   (y : u.CompatibleTerminals a)
   (f :∀ i, (a i).HasLevels k)
   (e : StageType.partiallyCapped ∈ k)
   (v : x.tower.support ⊆ U) (o : IsOpen V) (w : IsOpen U)
   (j : U ⊆ V) :
   ∃ z : CollaredTower V, z.collar = x.collar ∧ z.tower = u ∧ z.support ⊆ x.support ∧
     ∃ d, z.singletonFamily.TerminalDisks d ∧ diskImages d univ ⊆ U := by
 have t := y.pack <|show (u.extend a).Admissible from g ▸ x.admissible
 let z : CollaredTower V := ⟨x.collar, u, t.rootAdmissible, y.entrance.symm.trans (g ▸ x.sameBoundary),
    y.interior_subset_graft.trans (show (u.extend a).interiorSupport ⊆ _ from g ▸ x.occupiesExterior)⟩
 refine ⟨z, rfl, rfl,?_,?_⟩
 · exact union_subset_union Subset.rfl (g ▸ y.subset_graft)
 set N := U \ z.singletonFamily.support
 have no : IsOpen N := small_proper (z.singletonFamily.proper o) w j
 have aa (i : u.Terminal) : (a i).interiorSupport ⊆ N := by
   rw [show N = U\z.support from congr_arg (U \ ·) z.singletonFamily_w]
   exact subset_sdiff.mpr ⟨(((t.next _).trans ((u.extend a).nostrict)).trans (g ▸ v)),
       disjoint_union_right.mpr
        ⟨disjoint_left.mpr fun _ m => (x.occupiesExterior ((g.symm ▸ t.next i) m)).2, t.avoidsRoot _⟩⟩
 obtain ⟨d, m, n⟩ := z.apart_singletonFamily.complete
    (sdiff_subset_sdiff_left j : N ⊆ V\z.singletonFamily.support) no <| by
       intro i
       obtain ⟨_, g, u⟩ := (t.admissible _).exists_framedDisk (f i.2) e (aa _) no
       exact ⟨_, g.trans (y _), u⟩
 refine ⟨d, m,?_⟩
 rintro _ ⟨p, u1, rfl⟩
 rcases (mem_closedUnitDisk_iff.mp u1.2).lt_or_eq with h|h
 · exact (n _ u1 h).1
 exact ((y.subset_graft).trans (show (u.extend a).support ⊆ U from g ▸ v)) <| u.outlet_subset _ <| m.rim h

abbrev TerminalFamily (t : CollaredTower V) : Type := t.singletonFamily.Terminal → ambientSelfMap

/-- Terminal disk data for a collared tower with an uncapped root stage. -/
structure AdmissibleCaps (t : CollaredTower V) (d : t.TerminalFamily) : Prop where
   terminals : t.singletonFamily.TerminalDisks d
   uncappedRoot : ∃ l, t.tower.HasLevels (.uncapped::l)
   inessentialNeighborhood : HasInessentialNeighborhood V (t.tower.support ∪ diskImages d univ)

lemma exists_admissibleCaps
   (g : x.tower.HasLevels ((.uncapped::l)++[.partiallyCapped]))
   (w : HasInessentialNeighborhood V x.tower.support)
   (o : IsOpen V) (u : IsOpen U)
   (v : x.support ⊆ U) :
   ∃ t : CollaredTower V, t.collar = x.collar ∧ t.tower.HasLevels (.uncapped::l) ∧
      ∃ d : t.TerminalFamily, t.AdmissibleCaps d ∧ t.singletonFamily.cappedSupport d ⊆ U := by
 obtain ⟨M, j, e, a, s, n⟩ := w.local u (x.image.trans v)
 obtain ⟨b, c, b1, h, r, q⟩ := Tower.split_hasLevels g
 obtain ⟨z, z1, z2, y, d, p, m⟩ := exists_diskFamily q h r (show StageType.partiallyCapped ∈[.partiallyCapped] by simp)
   a o e s
 have f : z.tower.HasLevels (.uncapped::l) := z2 ▸ b1
 refine ⟨_, z1, f, _, ⟨p, ⟨_, f⟩,?_⟩,?_⟩
 · have p : z.tower.support ⊆ x.tower.support := by rw[q, z2]; exact h.subset_graft
   exact ⟨_, e, union_subset (p.trans a) m, s, n⟩
 refine union_subset ?_ (m.trans j)
 rw[singletonFamily_w]; exact y.trans v

end CollaredTower

end DifferentialTopology.Handles

end

end

end OAI
