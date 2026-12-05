module

public import OAI.DifferentialTopology.Handles.StandardSurface

namespace OAI

@[expose] public section

/-! Entering and crossing a seam. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

-- useful seam arithmetic
lemma diskInTorus_mem_of_circle {x} (i : x ∈ unitCircleSet) : diskInTorus x ∈ puncturedTorus :=
    (puncturedTorus_diskInTorus
   (show ‖x‖ ≤ 2 from (mem_unitCircleSet.mp i).le.trans one_le_two)).mpr (mem_unitCircleSet.mp i).ge
lemma openSeamAnnulus_diskInTorus {x} (i : x ∈ openSeamAnnulus) :
    diskInTorus x ∈ torusChartSource := (open_diskInTorus i.2.le).mpr i.1
lemma mem_circle_of_transition_norms {x} (i : x ∈ closedSeamAnnulus) (h : 1 ≤‖x‖)
    (j : 1 ≤‖sphereInversion x‖) : x ∈ unitCircleSet := by
 rw [norm_inversion, one_le_inv₀ (norm_pos_iff.mpr (closedSeamAnnulus_ne i))] at j
 exact mem_unitCircleSet.mpr (le_antisymm j h)

namespace HandleSites
variable (C : HandleSites)

def planeInclusion : ℂ → C.ambientSurface := C.sphereInclusion ∘ splitSphere.stereographic
lemma diffeoOn_planeInclusion : DiffeoOn C.planeInclusion C.planeChartSource :=
    (splitSphere.diffeoOn_stereographic.mono (subset_univ _)).join C.diffeoOn_sphereInclusion (fun _ i => C.sphereChartSource_stereographic.mpr i)

variable {p q : ScaledDisk} {x z : ℂ} {t t': twoTorus}

lemma seam_mem_planeChartSource (i : p ∈ C.sites) (w : x ∈ openSeamAnnulus) :
    p.parametrize x ∈ C.planeChartSource :=
    (C.mem_planeChartSource_iff i w.2.le).mpr w.1

lemma norm_parametrize_lt_one (i : p ∈ C.sites)
    (w : x ∈ closedSeamAnnulus) :‖p.parametrize x‖<1 :=
    C.norm_lt_one_on_doubleDisk i (p.parametrize_mem_doubleDisk w.2)

lemma seam_identification (i : p ∈ C.sites) (w : x ∈ openSeamAnnulus) :
 C.planeInclusion (p.parametrize x) = C.torusInclusion p (diskInTorus (sphereInversion x)) :=
    (C.sphere_eq_torus_iff i (C.sphereChartSource_stereographic.mpr (C.seam_mem_planeChartSource i w)) (openSeamAnnulus_diskInTorus (inversion_mem_openSeamAnnulus w))).mpr
    ⟨_, openSeamAnnulus_closedSeamAnnulus w, rfl, rfl⟩

lemma circle_identification (i : p ∈ C.sites) (w : x ∈ unitCircleSet) :
 C.planeInclusion (p.parametrize x) = C.torusInclusion p (diskInTorus x) := by
   have t := C.seam_identification i (unitCircle_subset_openSeamAnnulus w)
   rwa[inversion_eq_on_circle w] at t

lemma exists_seam_coordinates
    (i : p ∈ C.sites) (a : z ∈ C.planeChartSource) (b : t ∈ torusChartSource) (h : C.planeInclusion z = C.torusInclusion p t) :
   ∃ x ∈ openSeamAnnulus, z = p.parametrize x ∧ t = diskInTorus (sphereInversion x) := by
   have k := C.sphereChartSource_stereographic.mpr a
   obtain ⟨x, w, t, u⟩ := C.exists_seam_parametrization i k b ((C.sphere_eq_torus_iff i k b).mp h)
   exact ⟨_, w, splitSphere.stereographic_inj t.symm, u.symm⟩

lemma exists_circle_coordinates (i : p ∈ C.sites) (a : z ∈ C.puncturedPlane) (b : t ∈ puncturedTorus)
    (h : C.planeInclusion z = C.torusInclusion p t) : ∃ x ∈ unitCircleSet, z = p.parametrize x ∧ t = diskInTorus x := by
   obtain ⟨x, w, rfl, rfl⟩ := C.exists_seam_coordinates i (C.puncturedPlane_subset_chart a) (puncturedTorus_subset_chart b) h
   have u := mem_circle_of_transition_norms (openSeamAnnulus_closedSeamAnnulus w) ((C.mem_puncturedPlane_iff_of_disk i w.2.le).mp a)
       ((puncturedTorus_diskInTorus (inversion_mem_openSeamAnnulus w).2.le).mp b)
   exact ⟨_, u, rfl, by rw [inversion_eq_on_circle u]⟩

lemma torusInclusion_eq (a : p ∈ C.sites) (b : q ∈ C.sites) (u : t ∈ torusChartSource)
    (v : t' ∈ torusChartSource)
   (e : C.torusInclusion p t = C.torusInclusion q t') : p = q ∧ t = t' := by
 obtain rfl := C.pairwiseDisjoint_torus_images.elim a b (fun h => disjoint_left.mp h (mem_image_of_mem _ u)
      ⟨_, v, e.symm⟩)
 exact ⟨rfl, (C.diffeoOn_torusInclusion a).injOn u v e⟩

def handles : Set C.ambientSurface := ⋃p ∈ C.sites, C.torusInclusion p '' puncturedTorus
def surface : Set C.ambientSurface := C.planeInclusion '' C.puncturedDisk ∪ C.handles

lemma isCompact_handles : IsCompact C.handles := C.finite.isCompact_biUnion
    fun _ m => isCompact_puncturedTorus.image_of_continuousOn ((C.diffeoOn_torusInclusion m).cont.mono puncturedTorus_subset_chart)

lemma isCompact_surface : IsCompact C.surface :=
    (C.isCompact_puncturedDisk.image_of_continuousOn (C.diffeoOn_planeInclusion.cont.mono C.puncturedDisk_subset_chart)).union C.isCompact_handles
lemma plane_mem_surface (i : z ∈ C.puncturedDisk) : C.planeInclusion z ∈ C.surface :=
    Or.inl (mem_image_of_mem _ i)
lemma torus_mem_surface (i : p ∈ C.sites) (t) :
    t ∈ puncturedTorus → C.torusInclusion p t ∈ C.surface :=
 fun u => Or.inr (mem_iUnion₂.mpr ⟨_, i, mem_image_of_mem _ u⟩)

lemma mem_surface_iff {a : C.ambientSurface} :
   a ∈ C.surface ↔ a ∈ C.planeInclusion '' C.puncturedDisk ∨ ∃ p ∈ C.sites, a ∈ C.torusInclusion p '' puncturedTorus :=
 or_congr_right (by simp [handles])

lemma planeInclusion_mem_surface_iff (a : z ∈ C.planeChartSource) :
   C.planeInclusion z ∈ C.surface ↔ z ∈ closedUnitDisk := by
 constructor
 · intro i'
   rcases C.mem_surface_iff.mp i' with ⟨x, m, e⟩|⟨p, i, t, j, h⟩
   · exact C.diffeoOn_planeInclusion.injOn (C.puncturedDisk_subset_chart m) a e ▸ m.1
   obtain ⟨x, w, rfl, _⟩ := C.exists_seam_coordinates i a (puncturedTorus_subset_chart j) h.symm
   exact mem_closedUnitDisk_iff.mpr (C.norm_parametrize_lt_one i (openSeamAnnulus_closedSeamAnnulus w)).le
 intro h
 rcases C.mem_puncturedSphere_or_seam _ (C.sphereChartSource_stereographic.mpr a) with w|⟨p, i, x, j, u, g⟩
 · exact C.plane_mem_surface ⟨h, C.puncturedSphere_stereographic.mp w⟩
 cases splitSphere.stereographic_inj g
 have w : x ∈ openSeamAnnulus := ⟨j, u.trans_le one_le_two⟩
 rw[C.seam_identification i w]
 apply C.torus_mem_surface i _ <| (puncturedTorus_diskInTorus (inversion_mem_openSeamAnnulus w).2.le).mpr _
 rw [norm_inversion]
 exact (one_le_inv₀ (norm_pos_iff.mpr (closedSeamAnnulus_ne (openSeamAnnulus_closedSeamAnnulus w)))).mpr u.le

lemma torusInclusion_mem_surface (a : p ∈ C.sites) (h : t ∈ torusChartSource) :
    C.torusInclusion p t ∈ C.surface := by
 rcases puncturedTorus_compactOpenNhds _ h with u|⟨x, i, w, rfl⟩
 · exact C.torus_mem_surface a _ u
 have w : x ∈ openSeamAnnulus := ⟨i, w.trans_le one_le_two⟩
 have u := inversion_mem_openSeamAnnulus w
 have h := C.seam_identification a u
 rw [inversion_inversion] at h
 exact h ▸ (C.planeInclusion_mem_surface_iff (C.seam_mem_planeChartSource a u)).mpr
    (mem_closedUnitDisk_iff.mpr (C.norm_parametrize_lt_one a (openSeamAnnulus_closedSeamAnnulus u)).le)

def boundary : Set C.ambientSurface := C.planeInclusion '' unitCircleSet
lemma isCompact_boundary : IsCompact C.boundary :=
    isCompact_unitCircleSet.image_of_continuousOn (C.diffeoOn_planeInclusion.cont.mono (C.unitCircle_subset_puncturedDisk.trans C.puncturedDisk_subset_chart))
lemma boundary_subset_surface :
    C.boundary ⊆ C.surface := by rintro _ ⟨x, i, rfl⟩; exact C.plane_mem_surface (C.unitCircle_subset_puncturedDisk i)

lemma planeInclusion_boundary (a : z ∈ C.planeChartSource) :
     C.planeInclusion z ∈ C.boundary ↔ z ∈ unitCircleSet :=
   ⟨fun ⟨_, i, e⟩ => C.diffeoOn_planeInclusion.injOn (C.puncturedDisk_subset_chart (C.unitCircle_subset_puncturedDisk i)) a e ▸ i,
     fun h => mem_image_of_mem _ h⟩

lemma torusInclusion_boundary (a : p ∈ C.sites) (h : t ∈ torusChartSource) :
     C.torusInclusion p t ∉ C.boundary := by
 rintro ⟨x, i, e⟩
 obtain ⟨y, d, rfl, _⟩ := C.exists_seam_coordinates a (C.puncturedDisk_subset_chart (C.unitCircle_subset_puncturedDisk i)) h e
 exact (C.norm_parametrize_lt_one a (openSeamAnnulus_closedSeamAnnulus d)).ne (mem_unitCircleSet.mp i)

def interior : Set C.ambientSurface := C.surface \ C.boundary

lemma planeInclusion_mem_interior_iff (a : z ∈ C.planeChartSource) :
     C.planeInclusion z ∈ C.interior ↔ ‖z‖<1 := by
 simp [interior, C.planeInclusion_mem_surface_iff a, C.planeInclusion_boundary a]
 exact lt_iff_le_and_ne.symm

lemma torusInclusion_mem_interior (a : p ∈ C.sites) (h : t ∈ torusChartSource) :
    C.torusInclusion p t ∈ C.interior := ⟨C.torusInclusion_mem_surface a h, C.torusInclusion_boundary a h⟩

lemma isOpen_interior : IsOpen C.interior := by
 rw [isOpen_iff_mem_nhds]
 rintro _ ⟨h, u⟩
 rcases C.mem_surface_iff.mp h with ⟨x, i, rfl⟩|⟨p, a, t, j, rfl⟩
 · have b := C.puncturedDisk_subset_chart i
   have g :‖x‖<1 := (C.planeInclusion_mem_interior_iff b).mp ⟨C.plane_mem_surface i, u⟩
   refine mem_of_superset ((C.diffeoOn_planeInclusion.localDiffeoAt x b).image_mem_nhds (inter_mem (C.open_planeChartSource.mem_nhds b)
         (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr g)))) ?_
   rintro _ ⟨y, f, rfl⟩
   exact (C.planeInclusion_mem_interior_iff f.1).mpr (mem_ball_zero_iff.mp f.2)
 exact (((C.diffeoOn_torusInclusion a).image open_torusChartSource).eventually_mem (mem_image_of_mem _ (puncturedTorus_subset_chart j))).mono
   fun z ⟨_, j, e⟩ => e ▸ C.torusInclusion_mem_interior a j

end HandleSites

end DifferentialTopology.Handles

end

end

end OAI
