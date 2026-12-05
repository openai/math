module

public import OAI.DifferentialTopology.Handles.LocalFraming

/-! Independent changes of the framing at the outgoing circles. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

namespace HandleSites
variable (C : HandleSites)
 {j t : C.ambientSurface × ℂ → complexTwoSpace}
lemma relative_outlet_framing (i : C.Outlet) {a : unitCircle → unitCircle}
   (s :∀ x, SmoothAt a x)
   (e: ∀x,j=ᶠ[𝓝 (C.generatingCircle i.1 i.2 x,0)] t):
   SameBoundaryGerm (j ∘ C.outletChart i.1 i.2 a) (t ∘ C.outletChart i.1 i.2 a) := by
 apply mem_nhdsSet_iff_forall.mpr
 rintro _ ⟨x, rfl⟩
 let m : DiffeoOn _ _ := C.outletChart_diffeoOn i.2 i.1.prop s
 exact EventuallyEq.comp_tendsto ((C.outletChart_on_circle i.2 i.1 a x).symm ▸ e x)
    (m.localDiffeoAt _ (circleInPlane_attachingCircle x)).smoothAt.continuousAt

structure FramedParametrization
   (j t : C.ambientSurface × ℂ → complexTwoSpace)
   (A : Set C.Outlet) : Prop where
   chart : DiffeoOn t C.zeroSection
   agreesOn : EqOn j t C.zeroSection
   twists : ∀ i ∈ A, HasNullFrameLoop (t ∘ C.outletChart i.1 i.2 1)
   boundary : SameBoundaryGerm (j ∘ C.thickenedBase) (t ∘ C.thickenedBase)
   fixedElsewhere: ∀i:C.Outlet, i∉A → ∀x,j=ᶠ[𝓝 (C.generatingCircle i.1 i.2 x,0)] t

variable {t': C.ambientSurface × ℂ → complexTwoSpace} {A B : Set C.Outlet}
lemma FramedParametrization.extend_framedParametrization (p : C.FramedParametrization j t A)
    (b : C.FramedParametrization t t' B) :
 C.FramedParametrization j t' (A ∪ B) := by

 refine ⟨b.chart, p.agreesOn.trans b.agreesOn,?_, p.boundary.trans b.boundary,
  fun i w x => (p.fixedElsewhere _ (mt Or.inl w) x).trans (b.fixedElsewhere _ (mt Or.inr w) x)⟩
 intro i w
 by_cases h : i ∈ B
 · exact b.twists i h
 exact (p.twists i (w.resolve_right h)).congrNear
   (C.relative_outlet_framing i (a := 1) (fun _ => SmoothAt.const ..) (b.fixedElsewhere i h))

lemma exists_framedParametrization_singleton (k : DiffeoOn j C.zeroSection) (i : C.Outlet) :
    ∃ t, C.FramedParametrization j t {i} := by
 obtain ⟨h, a, v, w, m⟩ := C.adjust_framing_at_generator k i
 let t := changeNormalFrame j (planeRotation ∘ h)
 have e : EqOn j t C.zeroSection := by
    rintro ⟨x, z⟩ ⟨u, rfl⟩; simp[t]
 have r {v}: h =ᶠ[𝓝 v] (fun _=>1)→ j=ᶠ[𝓝 (v,(0:ℂ))]t:=by
   intro g
   filter_upwards [g.comp_tendsto continuousAt_fst] with z h
   simp only[comp_apply] at h
   simp [t, changeNormalFrame, h]

 refine ⟨t, ⟨?_, k.injOn.congr e⟩, e, by simpa using v, mem_nhdsSet_iff_forall.mpr ?_, fun i n x => r (m i n x)⟩
 · rintro ⟨x, _⟩ ⟨u, rfl⟩
   exact (ThickeningAt.tilt ⟨k.localDiffeoAt _ (show (x, 0) ∈ C.zeroSection from ⟨u, rfl⟩),
           Eventually.of_forall fun _ => rfl⟩
        ((a x).thenComp (planeRotation_smoothAt _)) (planeRotation_invertible _)).localDiffeoAt
 rintro _ ⟨x, rfl⟩
 exact EventuallyEq.comp_tendsto (r (w _
      (C.sphereChartSource_stereographic.mpr (C.puncturedDisk_subset_chart (C.unitCircle_subset_puncturedDisk x.prop)))))
      (C.diffeoOn_thickenedBase_attachingCircle.localDiffeoAt _ (circleInPlane_attachingCircle x)).smoothAt.continuousAt

lemma exists_framedParametrization (k : DiffeoOn j C.zeroSection) (A : Set C.Outlet) :
 ∃ t, C.FramedParametrization j t A := by
 induction A, Set.toFinite A using Set.Finite.induction_on with
 | empty =>
   exact ⟨j, k, eqOn_refl .., by simp, SameBoundaryGerm.refl, fun _ _ _ => EventuallyEq.rfl⟩
 | @insert i A _ _ q =>
   obtain ⟨t, p⟩ := q
   obtain ⟨u, b⟩ := C.exists_framedParametrization_singleton p.chart i
   rw[←singleton_union, union_comm]
   exact ⟨_, FramedParametrization.extend_framedParametrization _ p b⟩
end HandleSites

end DifferentialTopology.Handles

end

end

end OAI
