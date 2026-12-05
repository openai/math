module

public import OAI.DifferentialTopology.Handles.ScaledCircles

/-! The punctured disk in the model surface. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

/-- The model two-sphere with stereographic coordinates from the orthogonal splitting. -/
abbrev modelSphere := unitSphere (euclidean 3)
def splitSphere : OrthogonalSplit (euclidean 3) ℂ ℝ := splitOfDim (by simp[euclidean])
def modelOrientation : Orientation modelSphere ℂ := outward splitSphere.equiv

@[fun_prop] lemma continuous_stereographic : Continuous splitSphere.stereographic := continuous_iff_continuousAt.2 fun _ => (splitSphere.smoothAt_stereographic _).continuousAt

/--
Finite set of round disks with disjoint doubled disks, marking the locations of the handles.
-/
@[ext] structure HandleSites where
  sites : Set ScaledDisk
  finite : sites.Finite
  disjoint : sites.PairwiseDisjoint ScaledDisk.doubleDisk
  contained : ∀ p ∈ sites, p.doubleDisk ⊆ ball 0 1

namespace HandleSites
variable (C : HandleSites) {p q : ScaledDisk} {x y : ℂ}

instance : Finite C.sites := C.finite

def empty : HandleSites := ⟨∅, finite_empty, by simp, by simp⟩
@[simp] lemma sites_empty : empty.sites =∅ := rfl

lemma doubleDisk_eq (i : p ∈ C.sites) (j : q ∈ C.sites) (u : x ∈ p.doubleDisk)
    (v : x ∈ q.doubleDisk) : p = q :=
 C.disjoint.elim i j (fun h => disjoint_left.mp h u v)

lemma norm_lt_one_on_doubleDisk {p : ScaledDisk} (i : p ∈ C.sites) (u : y ∈ p.doubleDisk) :
    ‖y‖<1 := mem_ball_zero_iff.mp (C.contained p i u)

/-- Remove a pattern of holes. -/
def remainingPlane (D : Set ℂ) : Set ℂ := (⋃p ∈ C.sites, p.parametrize '' D)ᶜ

lemma remainingPlane_iff {D} :
    x ∈ C.remainingPlane D ↔ ∀ p ∈ C.sites, p.inverse.parametrize x ∉ D := by
 simp only [remainingPlane, mem_compl_iff, mem_iUnion, ScaledDisk.mem_image_iff]; exact not_exists.trans (forall_congr' fun _ => not_exists)

lemma local_remainingPlane {D} (h : D ⊆ closedDisk 2)
    (i : p ∈ C.sites) (u :‖x‖ ≤ 2) : p.parametrize x ∈ C.remainingPlane D ↔ x ∉ D := by
 rw [remainingPlane_iff]
 refine ⟨fun r => by have := r _ i; rwa [ScaledDisk.op_parametrize] at this, fun n q j a =>?_⟩
 cases C.doubleDisk_eq i j (p.parametrize_mem_doubleDisk u) (ScaledDisk.mem_image_iff.mpr (h a))
 rw [ScaledDisk.op_parametrize] at a; exact n a

def remainingSphere (D : Set ℂ) : Set modelSphere :=
    (splitSphere.stereographic '' (C.remainingPlane D)ᶜ)ᶜ
lemma remainingSphere_stereographic {D} :
    splitSphere.stereographic x ∈ C.remainingSphere D ↔ x ∈ C.remainingPlane D := by simp [remainingSphere, splitSphere.stereographic_inj.mem_set_image]
lemma remainingSphere_pole (D) : splitSphere.reflect.pole ∈ C.remainingSphere D := by
 rintro ⟨x, _, e⟩
 exact splitSphere.stereographic_ne x e

/-- Open part of the base. -/
def planeChartSource := C.remainingPlane (closedDisk (1/2))
def sphereChartSource := C.remainingSphere (closedDisk (1/2))

lemma isCompact_compl_planeChartSource : IsCompact C.planeChartSourceᶜ := by
 rw [planeChartSource, remainingPlane, compl_compl]
 exact C.finite.isCompact_biUnion (fun p _ => (isCompact_closedDisk _).image p.continuous_parametrize)

lemma open_planeChartSource : IsOpen C.planeChartSource :=
    isClosed_compl_iff.mp C.isCompact_compl_planeChartSource.isClosed

lemma open_sphereChartSource : IsOpen C.sphereChartSource :=
    (C.isCompact_compl_planeChartSource.image continuous_stereographic).isClosed.isOpen_compl

lemma mem_planeChartSource_iff (i : p ∈ C.sites) (u :‖x‖ ≤ 2) :
    p.parametrize x ∈ C.planeChartSource ↔ 1/2<‖x‖ := by
 rw [planeChartSource, C.local_remainingPlane _ i u, closedDisk_mem, not_le]
 exact closedBall_subset_closedBall (by norm_num)

/-- Core within the base. -/
def puncturedPlane := C.remainingPlane (ball 0 1)
def puncturedSphere := C.remainingSphere (ball 0 1)

lemma mem_puncturedPlane_iff_of_disk (i : p ∈ C.sites) (u :‖x‖ ≤ 2) :
    p.parametrize x ∈ C.puncturedPlane ↔ 1 ≤‖x‖ := by
 rw [puncturedPlane, C.local_remainingPlane _ i u, mem_ball_zero_iff, not_lt]
 exact ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)

lemma mem_puncturedPlane_iff :
    x ∈ C.puncturedPlane ↔ ∀ p ∈ C.sites, 1 ≤‖p.inverse.parametrize x‖ := by
 simp [puncturedPlane, remainingPlane_iff]

lemma puncturedPlane_subset_chart : C.puncturedPlane ⊆ C.planeChartSource := by
 intro z w
 rw [planeChartSource, C.remainingPlane_iff]
 intro p j
 apply closedDisk_mem.not.mpr
 linarith [C.mem_puncturedPlane_iff.mp w p j]

lemma puncturedPlane_closed : IsClosed C.puncturedPlane :=
    (isOpen_biUnion (fun p _ => (p.diffeoOn _).image isOpen_ball)).isClosed_compl

lemma isCompact_puncturedSphere : IsCompact C.puncturedSphere :=
    ((splitSphere.diffeoOn_stereographic.mono (subset_univ _)).image C.puncturedPlane_closed.isOpen_compl).isClosed_compl.isCompact

@[simp] lemma sphereChartSource_stereographic : splitSphere.stereographic x ∈ C.sphereChartSource ↔ x ∈ C.planeChartSource := C.remainingSphere_stereographic

@[simp] lemma puncturedSphere_stereographic : splitSphere.stereographic x ∈ C.puncturedSphere ↔ x ∈ C.puncturedPlane := C.remainingSphere_stereographic

lemma puncturedSphere_subset_chart : C.puncturedSphere ⊆ C.sphereChartSource := compl_subset_compl.mpr
    (image_mono (compl_subset_compl.mpr C.puncturedPlane_subset_chart))

lemma mem_puncturedSphere_or_seam (v : modelSphere) (d : v ∈ C.sphereChartSource) :
     v ∈ C.puncturedSphere ∨ ∃ p ∈ C.sites,∃ x : ℂ, 1/2<‖x‖ ∧ ‖x‖<1 ∧ v = splitSphere.stereographic (p.parametrize x) := by
 refine or_iff_not_imp_left.mpr fun h =>?_
 obtain ⟨z, g, rfl⟩ := notMem_compl_iff.mp h
 obtain ⟨p, i, x, m, rfl⟩ := mem_iUnion₂.mp (notMem_compl_iff.mp g)
 rw [mem_ball_zero_iff] at m
 exact ⟨_, i, _, (C.mem_planeChartSource_iff i (m.le.trans one_le_two)).mp (C.sphereChartSource_stereographic.mp d), m, rfl⟩

def puncturedDisk : Set ℂ := closedUnitDisk ∩ C.puncturedPlane
lemma isCompact_puncturedDisk : IsCompact C.puncturedDisk :=
    isCompact_closedUnitDisk.inter_right C.puncturedPlane_closed
lemma puncturedDisk_subset_chart : C.puncturedDisk ⊆ C.planeChartSource := fun _ w => C.puncturedPlane_subset_chart w.2

lemma puncturedPlane_mem_nhds_exterior : C.puncturedPlane ∈ 𝓝ˢ (ball 0 1)ᶜ := by
 have k := C.finite.isCompact_biUnion (fun p _ => p.isCompact_doubleDisk)
 have u : (ball 0 1)ᶜ ⊆ (⋃p ∈ C.sites, p.doubleDisk)ᶜ := compl_subset_compl.mpr
     (iUnion₂_subset C.contained)
 refine mem_of_superset (k.isClosed.isOpen_compl.mem_nhdsSet.mpr u) ?_
 refine compl_subset_compl.mpr ?_
 exact iUnion₂_mono fun _ _ => image_mono (ball_subset_closedBall.trans
       (closedBall_subset_closedBall one_le_two))

lemma unitCircle_subset_puncturedDisk : unitCircleSet ⊆ C.puncturedDisk := by
  intro x i
  refine ⟨mem_closedUnitDisk_iff.mpr (mem_unitCircleSet.mp i).le, subset_of_mem_nhdsSet C.puncturedPlane_mem_nhds_exterior ?_⟩
  simp[mem_unitCircleSet.mp i]

lemma circle_mem_puncturedDisk (i : p ∈ C.sites) (w : x ∈ unitCircleSet) :
    p.parametrize x ∈ C.puncturedDisk := by
   have w := mem_unitCircleSet.mp w
   have d :‖x‖ ≤ 2 := w.le.trans one_le_two
   exact ⟨mem_closedUnitDisk_iff.mpr (C.norm_lt_one_on_doubleDisk i (p.parametrize_mem_doubleDisk d)).le, (C.mem_puncturedPlane_iff_of_disk i d).mpr w.ge⟩

end HandleSites

end DifferentialTopology.Handles

end

end

end OAI
