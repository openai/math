module

public import OAI.DifferentialTopology.Handles.AdjustOutlets
public import OAI.DifferentialTopology.FramedHandles

/-! Extension of a disk framing from a collar of its boundary. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {d : ℂ → complexTwoSpace} {g : ambientSelfMap}

lemma exists_twisted_disk_thickening
    (e :∀ x ∈ unitCircleSet, ThickeningAt g d x)
    (u :∀ x ∈ closedUnitDisk, ImmersionAt d x) :
    ∃ (a : unitCircle → unitCircle) (h : ambientSelfMap), (∀ x, SmoothAt a x) ∧ (∀ x ∈ closedUnitDisk, ThickeningAt h d x) ∧ SameBoundaryGerm h (g ∘ rotateNormal a) := by
 obtain ⟨w, p⟩ := exists_thickening_of_immersion u
 have m (x : unitCircle) : SmoothAt (frameTransition g w) x.val := (e _ x.prop).frameTransition_smoothAt (p _ (circle_mem_closedDisk x))
 obtain ⟨a, y,-, M, l, r⟩ := nullhomotopic_conjugated_planeRotation (B := frameTransition g w ∘ (Subtype.val : unitCircle → ℂ))
     (C := fun _ => 1) isOpen_quarterTurnArc quarterTurnArc_nonempty
    (continuous_iff_continuousAt.mpr fun x => (m x).continuousAt.comp continuous_subtype_val.continuousAt)
    continuous_const (fun x => (e _ x.prop).invert (p _ (circle_mem_closedDisk x))) (fun _ => iso_one _)
 let v := g ∘ rotateNormal a
 let A := planeRotation ∘ a ∘ (radialDirection : ℂ → unitCircle)
 have q :∀ x ∈ unitCircleSet, ThickeningAt v d x := by
    intro x i
    have n : x ≠ 0 := norm_ne_zero_iff.mp (ne_of_eq_of_ne (mem_unitCircleSet.mp i) one_ne_zero)
    exact (e _ i).tilt (M := A) (by unfold A; fun_prop) (planeRotation_invertible _)

 have k : HomotopicOn (frameTransition v w) (fun _ => M) (unitCircleSet ∩ closedUnitDisk) (isomorphismLocus ℂ ℂ) := by
   let arg : ContinuousOn (radialDirection : ℂ → unitCircle) (unitCircleSet ∩ closedUnitDisk) := fun _ i =>
      (SmoothAt.radialDirection_smoothAt (unitSphere.ne (⟨_, i.1⟩ : unitCircle))).continuousAt.continuousWithinAt
   refine (r.front arg (mapsTo_univ ..)).congrNear ?_ (fun _ _ => rfl)
   intro x i
   rw[←(e x i.1).frameTransition_comp (p _ i.2),
        show v = changeNormalFrame g A from rfl, (e _ i.1).frameTransition_changeNormalFrame A, comp_apply, comp_apply]
   have n : (radialDirection x).val = x := by rw[←scale_radialDirection x, show radialDirection (‖x‖ • _) = radialDirection x by rw[scale_radialDirection],
         mem_unitCircleSet.mp i.1, one_smul]
   rw[n]; rfl

 obtain ⟨h, m, s, _⟩ := thickeningAt_handle isCompact_closedUnitDisk p isCompact_unitCircleSet q (mem_isomorphismLocus.mp l) k.swap
 exact ⟨_, h, y, m, mem_nhdsSet_iff_forall.mpr (by rintro _ ⟨x, rfl⟩; exact s _ x.prop)⟩

variable {C : HandleSites}
lemma surface_of_no_sites (e : C.sites =∅) :
    C.planeChartSource = univ ∧ C.puncturedDisk = closedUnitDisk ∧ C.surface = C.planeInclusion '' closedUnitDisk := by simp [HandleSites.planeChartSource, HandleSites.remainingPlane, HandleSites.puncturedDisk, HandleSites.puncturedPlane, HandleSites.surface, HandleSites.handles, e]

/-- A framed surface without handles is a thickened disk. -/
lemma empty_framedSurface
    (q : DiffeoOn g (zeroSlice closedUnitDisk)) :
    ∃ t : FramedSurface, t.sites.sites =∅ ∧ SameBoundaryGerm t.attachingBoundary.chart g ∧ t.image = g '' zeroSlice closedUnitDisk := by
 let C := HandleSites.empty
 have w := surface_of_no_sites (C := C) rfl
 have d : DiffeoOn C.thickenedBase univ :=
   by convert! (C.diffeoOn_planeInclusion.mono w.1.ge).prodMap (DiffeoOn.id univ); ext; simp
 let f := g ∘ invFunOn C.thickenedBase univ
 have e : f ∘ C.thickenedBase = g := funext fun _ => congr_arg _ (d.injOn.leftInvOn_invFunOn trivial)
 have z : C.thickenedBase '' zeroSlice closedUnitDisk = C.zeroSection := by
   simp [HandleSites.zeroSection, w.2.2, HandleSites.thickenedBase, zeroSlice, prodMap_image_prod]
 have r : DiffeoOn f C.zeroSection := by
    rw[←z]
    constructor
    · rintro _ ⟨x, m, rfl⟩
      exact LocalDiffeoAt.of_comp_localDiffeoAt (f := C.thickenedBase) ((e ▸ q).localDiffeoAt x m) (d.localDiffeoAt x trivial)
    rintro _ ⟨x, m, rfl⟩ _ ⟨y, n, rfl⟩ h; exact congr_arg _ ((e ▸ q).injOn m n h)

 let y : FramedDisk g univ := ⟨q.localDiffeoAt, by simp⟩
 let t : FramedSurface := ⟨C, f, r, e.symm ▸ y.nullFrameLoop, fun _ _ _ => 1, by simp [C], by simp [C]⟩
 exact ⟨t, rfl, e ▸ SameBoundaryGerm.refl, t.image_eq.trans
   (show f '' C.zeroSection = _ by rw[←z,←image_comp, e])⟩

/-- A cap for the first outgoing circle. -/
lemma exists_framed_disk (u : EmbeddingOn d closedUnitDisk)
    (e :∀ x ∈ unitCircleSet, ThickeningAt g d x) :
    ∃ a : unitCircle → unitCircle, (∀ v, SmoothAt a v) ∧ HasNullFrameLoop (g ∘ rotateNormal a) ∧
      ∃ t : FramedSurface, t.sites.sites =∅ ∧ SameBoundaryGerm t.attachingBoundary.chart (g ∘ rotateNormal a) ∧ t.image = d '' closedUnitDisk := by
 obtain ⟨a, h, y, m, w⟩ := exists_twisted_disk_thickening e u.immersionAt
 obtain ⟨t, n, r, z⟩ := empty_framedSurface (thickeningAt_diffeoOn m u.injOn)
 have l := r.trans w
 have : h '' zeroSlice closedUnitDisk = d '' closedUnitDisk := by
   ext
   refine ⟨?_,?_⟩
   · rintro ⟨⟨_, _⟩, ⟨b, rfl⟩, rfl⟩; exact ⟨_, b, (m _ b).apply_zero.symm⟩
   rintro ⟨x, b, rfl⟩; exact ⟨(x, 0), ⟨b, rfl⟩, (m x b).apply_zero⟩
 exact ⟨a, y, l.symm.left_nullFrameLoop, t, n, l, z.trans this⟩

end DifferentialTopology.Handles

end

end

end OAI
