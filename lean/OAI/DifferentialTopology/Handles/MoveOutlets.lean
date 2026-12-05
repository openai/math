module

public import OAI.DifferentialTopology.Handles.GlueStages

/-! Simultaneous displacement of outgoing attaching circles. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

namespace HandleSites

variable (C : HandleSites) (z : ScaledDisk)

/-- Can pull back by z. -/
def FitsInside :=∀ p ∈ C.sites, p.doubleDisk ⊆ z.openDisk

lemma exists_rescaled_handleSites (h : C.FitsInside z) :∃ T :
    HandleSites, z.compose '' T.sites = C.sites := by
 let T : HandleSites := {
    sites := z.inverse.compose '' C.sites
    finite := C.finite.image _
    disjoint := by
       rintro _ ⟨p, i, rfl⟩ _ ⟨q, j, rfl⟩ n
       rw [Function.onFun, ScaledDisk.doubleDisk_compose, ScaledDisk.doubleDisk_compose]
       exact Disjoint.image (C.disjoint i j (mt (congrArg _) n))
           z.inverse.injective_parametrize.injOn (subset_univ _) (subset_univ _)
    contained := by
       rintro _ ⟨p, i, rfl⟩
       rw[ScaledDisk.doubleDisk_compose]
       exact image_subset_iff.mpr fun _ m => ScaledDisk.mem_image_iff.mp (h p i m)
 }
 refine ⟨T,?_⟩
 change z.compose '' z.inverse.compose '' C.sites = _
 rw [←image_comp, show z.compose ∘ z.inverse.compose = id from funext (z.compose_op), image_id]

lemma isCompact_union_doubleDisks : IsCompact (⋃p ∈ C.sites, p.doubleDisk) :=
    C.finite.isCompact_biUnion fun p _ => p.isCompact_doubleDisk

lemma fitsInside_near :
    ∀ᶠr:ℝ in 𝓝 1, 0<r ∧ ∀h:0<r,C.FitsInside ⟨0,r,h⟩ :=by
 filter_upwards [lt_mem_nhds (zero_lt_one' ℝ),
    DifferentialTopology.eventually_uniform_on_compact C.isCompact_union_doubleDisks
      (q := fun r : ℝ => fun x : ℂ => ‖x‖ < r)
      (y := 1) (fun _ k => (continuousAt_snd.norm.eventually_lt continuousAt_fst) (mem_ball_zero_iff.mp (iUnion₂_subset C.contained k)))] with r i j
 refine ⟨i, fun h p m x n => ScaledDisk.mem_image_iff.mpr (mem_ball_zero_iff.mpr ?_)⟩
 simp only [ScaledDisk.inverse, ScaledDisk.parametrize, smul_zero, zero_add, norm_smul, Real.norm_of_nonneg (inv_pos.mpr i).le]
 rw [inv_mul_lt_iff₀ i, mul_one]
 exact j x (mem_iUnion₂.mpr ⟨_, m, n⟩)

variable {C z}
lemma puncturedPlane_bij {T : HandleSites} (b : z.compose '' T.sites = C.sites) {x : ℂ} :
    z.parametrize x ∈ C.puncturedPlane ↔ x ∈ T.puncturedPlane := by
  rw [C.mem_puncturedPlane_iff, T.mem_puncturedPlane_iff,←b, forall_mem_image]
  have h (p) : (z.compose p).inverse.parametrize (z.parametrize x) = p.inverse.parametrize x := by
     apply (z.compose p).injective_parametrize; simp
  simp_rw[h]

lemma planeChartSource_bij {T : HandleSites} (b : z.compose '' T.sites = C.sites) {x : ℂ} :
    z.parametrize x ∈ C.planeChartSource ↔ x ∈ T.planeChartSource := by
  rw [planeChartSource, planeChartSource, C.remainingPlane_iff, T.remainingPlane_iff,←b, forall_mem_image]
  have h (p) : (z.compose p).inverse.parametrize (z.parametrize x) = p.inverse.parametrize x := by
     apply (z.compose p).injective_parametrize; simp
  simp_rw[h]

variable (C)
def surfaceOver (K : Set ℂ) : Set C.ambientSurface :=
    C.planeInclusion '' (K ∩ C.puncturedPlane) ∪ C.handles

variable {C}
lemma surfaceOver_compact {K : Set ℂ} (k : IsCompact K) : IsCompact (C.surfaceOver K) :=
   ((k.inter_right C.puncturedPlane_closed).image_of_continuousOn
     (C.diffeoOn_planeInclusion.cont.mono ((inter_subset_right).trans C.puncturedPlane_subset_chart))).union C.isCompact_handles
lemma surfaceOver_unitDisk (C : HandleSites) : C.surfaceOver closedUnitDisk = C.surface := rfl

lemma image_surface_eq_surfaceOver {T : HandleSites} (b : z.compose '' T.sites = C.sites) :
    T.inclusion C z '' T.surface = C.surfaceOver z.closedDisk := by
 rw[(CompatibleSites.compatible_of_image_eq b).image_surface_eq, surfaceOver, handles, ←b, biUnion_image]

 have h : z.parametrize '' T.puncturedDisk = z.closedDisk ∩ C.puncturedPlane := by
   ext; rw[ScaledDisk.mem_image_iff, mem_inter_iff, ScaledDisk.closedDisk, ScaledDisk.mem_image_iff, puncturedDisk,
      mem_inter_iff,←puncturedPlane_bij b, ScaledDisk.parametrize_op]
 rw[h]

end HandleSites

end DifferentialTopology.Handles

end

end

end OAI
