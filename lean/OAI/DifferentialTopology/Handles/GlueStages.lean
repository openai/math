module

public import OAI.DifferentialTopology.Handles.CompareSurfaces

/-! Gluing framed surfaces along their attaching circles. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

namespace HandleSites

variable (T : HandleSites) (a : ScaledDisk → HandleSites)
-- T specifies the sites where the smaller surfaces are inserted.

def nestedSites := ⋃p ∈ T.sites, p.compose '' (a p).sites

lemma inside_compose {p q} (i : q ∈ (a p).sites) :
   (p.compose q).doubleDisk ⊆ p.openDisk := by
 rw[ScaledDisk.doubleDisk_compose]
 exact image_mono ((a p).contained q i)

lemma _root_.OAI.DifferentialTopology.Handles.ScaledDisk.openDisk_subset_closedDisk
    (p : ScaledDisk) : p.openDisk ⊆ p.closedDisk := by
 rw[ScaledDisk.closedDisk_shell]
 exact subset_union_left

def assemble : HandleSites where
   sites := T.nestedSites a
   finite := T.finite.biUnion <| fun p _ => (a p).finite.image _
   disjoint := by
      intro u i v j n
      obtain ⟨p, w, q, m, rfl⟩ := mem_iUnion₂.mp i
      obtain ⟨r, t, s, d, rfl⟩ := mem_iUnion₂.mp j

      change Disjoint _ _
      by_cases k : p = r
      · subst r
        rw[ScaledDisk.doubleDisk_compose, ScaledDisk.doubleDisk_compose]
        exact Disjoint.image ((a p).disjoint m d (mt (congrArg _) n)) p.injective_parametrize.injOn (subset_univ _) (subset_univ _)
      exact Disjoint.mono ((inside_compose a m).trans (p.openDisk_subset_closedDisk.trans p.closedDisk_doubleDisk))
          ((inside_compose a d).trans (r.openDisk_subset_closedDisk.trans r.closedDisk_doubleDisk))
          (T.disjoint w t k)
   contained := by
     intro x d
     obtain ⟨p, w, q, m, rfl⟩ := mem_iUnion₂.mp d
     exact (inside_compose a m).trans ((p.openDisk_subset_closedDisk.trans p.closedDisk_doubleDisk).trans (T.contained _ w))

variable {p q r : ScaledDisk}

lemma mem_assembled_sites : r ∈ (T.assemble a).sites ↔ ∃ p ∈ T.sites,∃ q ∈
    (a p).sites, p.compose q = r := by simp [assemble, nestedSites]

lemma continuousInto (i : p ∈ T.sites) (j : q ∈ (a p).sites) : p.compose q ∈ (T.assemble a).sites :=
   (T.mem_assembled_sites a).mpr ⟨_, i, _, j, rfl⟩

lemma puncturedPlane_subset_assembled : T.puncturedPlane ⊆ (T.assemble a).puncturedPlane := by
 refine compl_subset_compl.mpr (iUnion₂_subset ?_)
 intro r k
 obtain ⟨p, i, q, m, rfl⟩ := (T.mem_assembled_sites a).mp k
 exact (((p.compose q).openDisk_subset_closedDisk.trans (p.compose q).closedDisk_doubleDisk).trans (inside_compose a m)).trans
         (fun _ h => mem_iUnion₂.mpr ⟨_, i, h⟩)

lemma mem_assembled_puncturedPlane_iff (i : p ∈ T.sites) {x : ℂ} (h : x ∈ closedUnitDisk) :
  p.parametrize x ∈ (T.assemble a).puncturedPlane ↔ x ∈ (a p).puncturedPlane := by
 rw[puncturedPlane, puncturedPlane, remainingPlane_iff, remainingPlane_iff]
 constructor
 · intro w q j n
   refine w _ (T.continuousInto a i j) ?_
   rw [show (p.compose q).inverse.parametrize (p.parametrize x) = q.inverse.parametrize x by apply (p.compose q).injective_parametrize; simp]
   exact n
 intro w r j z
 obtain ⟨t, m, q, d, rfl⟩ := (T.mem_assembled_sites a).mp j
 have y := inside_compose a d (ScaledDisk.mem_image_iff.mpr <| ball_subset_closedBall.trans
       (closedBall_subset_closedBall one_le_two) z)
 obtain rfl := T.doubleDisk_eq i m (p.closedDisk_doubleDisk (mem_image_of_mem _ h))
        (t.closedDisk_doubleDisk (t.openDisk_subset_closedDisk y))
 rw [show (p.compose q).inverse.parametrize (p.parametrize x) = q.inverse.parametrize x by apply (p.compose q).injective_parametrize; simp] at z
 exact w _ d z

lemma compatible_assembledSites (i : p ∈ T.sites) : (a p).CompatibleSites (T.assemble a) p where
 sitesMapTo _ := T.continuousInto a i
 contained _ w := (T.mem_assembled_puncturedPlane_iff a i w.1).mpr w.2

def baseImage : Set (T.assemble a).ambientSurface := (T.assemble a).planeInclusion '' T.puncturedDisk

def insertSurface (p : ScaledDisk) : (a p).ambientSurface → (T.assemble a).ambientSurface :=
    (a p).inclusion (T.assemble a) p
def insertedImage (p : ScaledDisk) : Set (T.assemble a).ambientSurface :=
    T.insertSurface a p '' (a p).surface

lemma puncturedDisk_subset_assembled : T.puncturedDisk ⊆ (T.assemble a).puncturedDisk := fun _ w => ⟨w.1, T.puncturedPlane_subset_assembled a w.2⟩

lemma assembled_surface_eq_union :
    (T.assemble a).surface = T.baseImage a ∪ ⋃p ∈ T.sites, T.insertedImage a p := by
 apply Subset.antisymm
 · intro z i
   rcases (T.assemble a).mem_surface_iff.mp i with ⟨x, w, rfl⟩|⟨r, k, t, m, rfl⟩
   · by_cases h : x ∈ T.puncturedPlane
     · exact Or.inl ⟨_, ⟨w.1, h⟩, rfl⟩
     obtain ⟨p, j, y, n, rfl⟩ := mem_iUnion₂.mp (notMem_compl_iff.mp h)
     have u := mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp n).le
     have b : y ∈ (a p).puncturedDisk := ⟨u, (T.mem_assembled_puncturedPlane_iff a j u).mp w.2⟩

     exact Or.inr (mem_iUnion₂.mpr ⟨p, j, _, (a p).plane_mem_surface b, ((T.compatible_assembledSites a j).inclusion_agrees_near_base b).eq_of_nhds⟩)
   obtain ⟨p, j, q, d, rfl⟩ := (T.mem_assembled_sites a).mp k
   exact Or.inr (mem_iUnion₂.mpr ⟨p, j, _, (a p).torus_mem_surface d _ m, (T.compatible_assembledSites a j).inclusion_torusInclusion d (puncturedTorus_subset_chart m)⟩)
 refine union_subset (image_subset_iff.mpr fun _ i =>
      (T.assemble a).plane_mem_surface (T.puncturedDisk_subset_assembled a i)) (iUnion₂_subset fun p j =>?_ )
 exact image_subset_iff.mpr ((T.compatible_assembledSites a j).mapsTo_surface (fun _ w => mem_closedUnitDisk_iff.mpr
    (T.norm_lt_one_on_doubleDisk j (p.closedDisk_doubleDisk ⟨_, w, rfl⟩)).le))

lemma overlap_has_disk_coordinates
  (i : p ∈ T.sites) {x : ℂ}
  (k : x ∈ (T.assemble a).puncturedPlane)
  {y} (w : y ∈ (a p).surface)
  (e : (T.assemble a).planeInclusion x = T.insertSurface a p y) :
    ∃ u ∈ (a p).puncturedDisk, x = p.parametrize u ∧ (a p).planeInclusion u = y := by
 rcases (a p).mem_surface_iff.mp w with ⟨z, h, rfl⟩|⟨q, d, t, m, rfl⟩
 · exact ⟨_, h, (T.assemble a).diffeoOn_planeInclusion.injOn ((T.assemble a).puncturedPlane_subset_chart k)
       ((T.assemble a).puncturedPlane_subset_chart ((T.compatible_assembledSites a i).contained h))
       (e.trans ((T.compatible_assembledSites a i).inclusion_agrees_near_base h).eq_of_nhds), rfl⟩
 obtain ⟨u, n, rfl, rfl⟩ := (T.assemble a).exists_circle_coordinates (T.continuousInto a i d) k m
     (e.trans ((T.compatible_assembledSites a i).inclusion_torusInclusion d (puncturedTorus_subset_chart m)))
 exact ⟨_, (a p).circle_mem_puncturedDisk d n, by rw[ScaledDisk.compose_parametrize]; rfl, (a p).circle_identification d n⟩

lemma overlap_has_boundary_coordinates (i : p ∈ T.sites)
   {x : ℂ} (k : x ∈ T.puncturedDisk) {y} (w : y ∈ (a p).surface)
   (e : (T.assemble a).planeInclusion x = T.insertSurface a p y) :
   ∃ u ∈ unitCircleSet, x = p.parametrize u ∧ (a p).planeInclusion u = y := by
 obtain ⟨z, h, rfl, u⟩ := T.overlap_has_disk_coordinates a i (T.puncturedPlane_subset_assembled a k.2) w e

 have r := mem_closedUnitDisk_iff.mp h.1
 exact ⟨_, mem_unitCircleSet.mpr (r.antisymm ((T.mem_puncturedPlane_iff_of_disk i (r.trans one_le_two)).mp k.2)), rfl, u⟩

lemma compose_unique (i : p ∈ T.sites) (j : q ∈ T.sites) {s}
    (k : r ∈ (a p).sites) (h : s ∈ (a q).sites)
    (e : p.compose r = q.compose s) : p = q :=
 have w := (p.compose r).center_mem_doubleDisk
 T.doubleDisk_eq i j (p.closedDisk_doubleDisk (p.openDisk_subset_closedDisk (inside_compose a k w)))
    (q.closedDisk_doubleDisk (q.openDisk_subset_closedDisk (inside_compose a h (e ▸ w))))

lemma inserted_sites_eq (i : p ∈ T.sites) (j : q ∈ T.sites)
    {z} (m : z ∈ (a p).puncturedDisk) {y} (r : y ∈ (a q).surface)
    (e : T.insertSurface a p ((a p).planeInclusion z) = T.insertSurface a q y) : p = q := by
 obtain ⟨w, t, h, _⟩ := T.overlap_has_disk_coordinates a j ((T.compatible_assembledSites a i).contained m) r
     (((T.compatible_assembledSites a i).inclusion_agrees_near_base m).eq_of_nhds.symm.trans e)
 exact T.doubleDisk_eq i j (p.closedDisk_doubleDisk ⟨_, m.1, rfl⟩) (q.closedDisk_doubleDisk ⟨_, t.1, h.symm⟩)

lemma insertedImage_permute : T.sites.PairwiseDisjoint (T.insertedImage a) := by
 intro p i q j n; rw[Function.onFun, disjoint_left]
 rintro _ ⟨x, v, rfl⟩ ⟨y, w, e⟩
 apply n
 rcases (a p).mem_surface_iff.mp v with ⟨z, m, rfl⟩|⟨r, k, t, o, rfl⟩
 · exact T.inserted_sites_eq a i j m w e.symm
 rcases (a q).mem_surface_iff.mp w with ⟨z, m, rfl⟩|⟨s, h, u, g, rfl⟩
 · exact (T.inserted_sites_eq a j i m v e).symm

 dsimp only [insertSurface] at e
 rw[(T.compatible_assembledSites a i).inclusion_torusInclusion k (puncturedTorus_subset_chart o), (T.compatible_assembledSites a j).inclusion_torusInclusion h (puncturedTorus_subset_chart g)] at e
 exact T.compose_unique a i j k h ((T.assemble a).torusInclusion_eq (T.continuousInto a i k)
            (T.continuousInto a j h) (puncturedTorus_subset_chart o) (puncturedTorus_subset_chart g) e.symm).1

end HandleSites

end DifferentialTopology.Handles

end

end

end OAI
