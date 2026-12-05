module

public import OAI.DifferentialTopology.Handles.SurfaceSpine.RadialProfile

/-! Coordinates for a disk with handles near its attaching circles. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles.SurfaceSpine
open GeometricTopology.EmbeddedArc GeometricTopology.SmoothEmbedding
open scoped ContDiff unitInterval

end SurfaceSpine
open SurfaceSpine
namespace HandleSites

variable (C : HandleSites) {p q : ScaledDisk} {x y z w : ℂ}

lemma planeChartSource_avoids_centers (h : x ∈ C.planeChartSource) : x ∉ C.siteCenters := by
 rintro ⟨p, j, rfl⟩
 exact C.remainingPlane_iff.mp h p j (by rw[←p.parametrize_zero, p.op_parametrize]; simp)
lemma disk_ne_center_of_nonzero (j : p ∈ C.sites) (m :‖x‖ ≤ 2) (n : x ≠ 0) :
    p.parametrize x ∉ C.siteCenters := by
 rintro ⟨q, u, e⟩
 cases C.doubleDisk_eq j u (p.parametrize_mem_doubleDisk m) (e ▸ q.center_mem_doubleDisk)
 exact n (p.injective_parametrize (p.parametrize_zero.trans e)).symm

lemma exists_halfDisk_of_not_mem_chart (h : x ∉ C.planeChartSource) :
    ∃ p ∈ C.sites, x ∈ p.parametrize '' closedDisk (1/2) := by
 simpa using mem_iUnion₂.mp (notMem_compl_iff.mp h)

open Classical in
def extendedPlaneChart (x : ℂ) : C.ambientSurface :=
 if h : x ∈ C.planeChartSource then C.planeInclusion x else
 let p := (C.exists_halfDisk_of_not_mem_chart h).choose
 C.torusInclusion p (SurfaceSpine.torusParam (sphereInversion (p.inverse.parametrize x)))

lemma extendedPlaneChart_eq_planeInclusion (h : x ∈ C.planeChartSource) :
    C.extendedPlaneChart x = C.planeInclusion x := dite_eq_left h

lemma extendedPlaneChart_on_handle (j : p ∈ C.sites) (u :‖x‖<2) :
 C.extendedPlaneChart (p.parametrize x) = C.torusInclusion p (SurfaceSpine.torusParam (sphereInversion x)) := by

 by_cases h : p.parametrize x ∈ C.planeChartSource
 · have w : x ∈ openSeamAnnulus := ⟨(C.mem_planeChartSource_iff j u.le).mp h, u⟩
   rw[C.extendedPlaneChart_eq_planeInclusion h, C.seam_identification j w, torusParam_on_disk (inversion_mem_openSeamAnnulus w).2.le]

 rw[extendedPlaneChart, dite_eq_right h]
 have z := (C.exists_halfDisk_of_not_mem_chart h).choose_spec
 have v := C.doubleDisk_eq z.1 j (image_mono (closedBall_subset_closedBall
    (by norm_num : (1 : ℝ)/2 ≤ 2)) z.2) (p.parametrize_mem_doubleDisk u.le)
 change C.torusInclusion _ (SurfaceSpine.torusParam _) = _
 rw [v, p.op_parametrize]

lemma torusParam_mem_chart {x : ℂ} (u :‖x‖<2) (n : x ≠ 0) : SurfaceSpine.torusParam
    (sphereInversion x) ∈ torusChartSource := by
   rintro ⟨y, m, h⟩
   replace m := closedDisk_mem.mp m
   rw[←torusParam_on_disk (m.trans (by norm_num))] at h
   cases injective_torusParam h
   rw [norm_inversion] at m
   have a := (inv_lt_inv₀ zero_lt_two (norm_pos_iff.mpr n)).mpr u
   linarith

lemma exists_puncturedDisk_coordinates (h : x ∉ C.planeChartSource) (n : x ∉ C.siteCenters) :
 ∃ (p : ScaledDisk) (z : ℂ), p ∈ C.sites ∧ ‖z‖<2 ∧ z ≠ 0 ∧ p.parametrize z = x := by
 obtain ⟨p, j, z, k, rfl⟩ := C.exists_halfDisk_of_not_mem_chart h
 exact ⟨_, _, j, (closedDisk_mem.mp k).trans_lt (by norm_num),
    fun e => n ⟨_, j, (e.symm ▸ p.parametrize_zero).symm⟩, rfl⟩

lemma mem_filling_iff_norm_le_one (n : x ∉ C.siteCenters) :
   LocalDiffeoAt C.extendedPlaneChart x ∧ (C.extendedPlaneChart x ∈ C.surface ↔ ‖x‖ ≤ 1) ∧ C.extendedPlaneChart x ∉ C.axisCircles := by

 by_cases a : x ∈ C.planeChartSource
 · rw[C.extendedPlaneChart_eq_planeInclusion a]
   exact ⟨(C.diffeoOn_planeInclusion.localDiffeoAt _ a).congrNear ((C.open_planeChartSource.eventually_mem a).mono fun _ h => C.extendedPlaneChart_eq_planeInclusion h),
     (C.planeInclusion_mem_surface_iff a).trans mem_closedUnitDisk_iff, C.planeInclusion_not_mem_axisCircles a⟩

 obtain ⟨p, z, j, u, d, rfl⟩ := C.exists_puncturedDisk_coordinates a n
 have q := torusParam_mem_chart u d
 rw [extendedPlaneChart_on_handle _ j u]
 refine ⟨?_, iff_of_true (C.torusInclusion_mem_surface j q) (C.norm_lt_one_on_doubleDisk j (p.parametrize_mem_doubleDisk u.le)).le,
   mt (C.torusInclusion_axisCircles j q).mp (SurfaceSpine.torusParam_avoids_axes _)⟩
 refine ((p.inverse.diffeo.localDiffeoAt (p.parametrize z)).join (show LocalDiffeoAt (C.torusInclusion p ∘ SurfaceSpine.torusParam ∘ sphereInversion)
     (p.inverse.parametrize (p.parametrize z)) by
       rw[p.op_parametrize]
       exact (inverseGerms_inversion d).localDiffeoAt.join ((SurfaceSpine.localDiffeoAt_torusParam _).join ((C.diffeoOn_torusInclusion j).localDiffeoAt _ q)))).congrNear ?_
 have h :‖p.inverse.parametrize (p.parametrize z)‖<2 := by rwa[p.op_parametrize]
 filter_upwards[(p.inverse.continuous_parametrize.norm.continuousAt.eventually (gt_mem_nhds h))] with x e
 exact (congrArg _ (p.parametrize_op x)).symm.trans (C.extendedPlaneChart_on_handle j e)

lemma unique_disk_preimage (j : p ∈ C.sites) (a : x ∈ C.planeChartSource) (u :‖z‖<2) (d : z ≠ 0)
 (e : C.extendedPlaneChart x = C.extendedPlaneChart (p.parametrize z)) : x = p.parametrize z := by
 rw[C.extendedPlaneChart_on_handle j u, C.extendedPlaneChart_eq_planeInclusion a] at e
 obtain ⟨w, v, rfl, h⟩ := C.exists_seam_coordinates j a (torusParam_mem_chart u d) e
 rw[←torusParam_on_disk (inversion_mem_openSeamAnnulus v).2.le] at h
 have a' := congrArg sphereInversion (injective_torusParam h)
 rw[inversion_inversion, inversion_inversion] at a'
 rw [a']

lemma diffeoOn_compl_centers : DiffeoOn C.extendedPlaneChart C.siteCentersᶜ := by
 refine ⟨fun _ h => (C.mem_filling_iff_norm_le_one h).1, fun x u y v e =>?_⟩
 by_cases s : x ∈ C.planeChartSource
 · by_cases t : y ∈ C.planeChartSource
   · rw [extendedPlaneChart_eq_planeInclusion _ s, extendedPlaneChart_eq_planeInclusion _ t] at e; exact C.diffeoOn_planeInclusion.injOn s t e
   obtain ⟨_, _, j, k, d, rfl⟩ := C.exists_puncturedDisk_coordinates t v
   exact C.unique_disk_preimage j s k d e
 obtain ⟨p, z, i, l, k, rfl⟩ := C.exists_puncturedDisk_coordinates s u
 by_cases t : y ∈ C.planeChartSource
 · exact (C.unique_disk_preimage i t l k e.symm).symm
 obtain ⟨_, _, j, a, d, rfl⟩ := C.exists_puncturedDisk_coordinates t v
 rw [extendedPlaneChart_on_handle _ i l, extendedPlaneChart_on_handle _ j a] at e
 obtain ⟨rfl, h⟩ := C.torusInclusion_eq i j (torusParam_mem_chart l k) (torusParam_mem_chart a d) e
 have r := congrArg sphereInversion (injective_torusParam h)
 rw [inversion_inversion, inversion_inversion] at r
 rw[r]

lemma image_extendedPlaneChart_eq_compl_axes :
 C.extendedPlaneChart '' (closedUnitDisk \ C.siteCenters) = C.surface \ C.axisCircles := by
 refine Subset.antisymm ?_ ?_
 · rintro _ ⟨x, m, rfl⟩
   exact ⟨(C.mem_filling_iff_norm_le_one m.2).2.1.mpr (mem_closedUnitDisk_iff.mp m.1), (C.mem_filling_iff_norm_le_one m.2).2.2⟩
 rintro y ⟨d, n⟩
 rcases C.mem_surface_iff.mp d with ⟨x, u, rfl⟩| ⟨p, j, t, v, rfl⟩
 · exact ⟨_, ⟨u.1, C.planeChartSource_avoids_centers (puncturedDisk_subset_chart C u)⟩, C.extendedPlaneChart_eq_planeInclusion (puncturedDisk_subset_chart C u)⟩
 obtain ⟨x, rfl⟩ := exists_torusParam_off_axes (mt (C.torusInclusion_axisCircles j (puncturedTorus_subset_chart v)).mpr n)

 have z : 1 ≤‖x‖ := le_of_not_gt (fun e => v
    ⟨_, mem_ball_zero_iff.mpr e, (torusParam_on_disk (e.le.trans one_le_two)).symm⟩)
 have l :‖sphereInversion x‖<2 := by
    rw[norm_inversion]; exact (inv_le_one_of_one_le₀ z).trans_lt one_lt_two

 refine ⟨_, ⟨mem_closedUnitDisk_iff.mpr ((C.norm_lt_one_on_doubleDisk j (p.parametrize_mem_doubleDisk l.le)).le),
    C.disk_ne_center_of_nonzero j l.le (inversion_ne_zero (norm_pos_iff.mp (one_pos.trans_le z)))⟩,?_⟩
 rw[extendedPlaneChart_on_handle _ j l, inversion_inversion]

end HandleSites

end DifferentialTopology.Handles

end

end

end OAI
