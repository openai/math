module

public import OAI.DifferentialTopology.Handles.FrameDisk

namespace OAI

@[expose] public section

/-! Extending a prescribed thick germ along a symplectic curve. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

namespace HandleSites
variable (C : HandleSites)
variable {p : ScaledDisk} {a b : C.ambientSurface × ℂ → complexTwoSpace} {f : C.ambientSurface → complexTwoSpace}
variable {R : Set C.ambientSurface}

lemma prescribe_normal_germs
    (h :∀ v, ThickeningAt a f v)
    (i : p ∈ C.sites) (r : TorusFactor)
    (c :∀ v, ThickeningAt b f (C.generatingCircle p r v))
    (s : detSign (frameTransition b a (C.generatingCircle p r 1)) = 1)
    (k : IsCompact R) (n : R ⊆ C.sphereInclusion '' C.sphereChartSource ∪ C.axisCircles)
    (l : Disjoint R (C.torusInclusion p '' torusChartSource)) :
    ∃ w : C.ambientSurface × ℂ → complexTwoSpace, (∀ v, ThickeningAt w f v) ∧
      (∀v∈R, w=ᶠ[𝓝 (v,0)]a)∧
      ∀v,w=ᶠ[𝓝 (C.generatingCircle p r v,0)] b:=by
 let g := C.generatingCircle p r
 let V := planeRotation_loop (A := frameTransition b a ∘ g)
   (continuous_iff_continuousAt.mpr fun x =>
     ((c x).frameTransition_smoothAt (h _)).continuousAt.comp ((C.generatingCircle_embeddingOn i r).immersionAt _ trivial).smoothAt.continuousAt)
   (fun x => (c x).invert (h _)) s isOpen_quarterTurnArc quarterTurnArc_nonempty
 obtain ⟨j, t, m, e⟩ := V
 obtain ⟨u, d, z, v, o⟩ := C.extend_circle_map_from_generator i r t m
 let U := planeRotation ∘ u
 have E {x} (y : x ∈ R) : U x = 1 := by
   refine Eq.trans (congr_arg planeRotation (show u x = 1 from ?_)) planeRotation_one
   rcases n y with ⟨_, i', rfl⟩|d
   · exact (v _ i').eq_of_nhds

   obtain ⟨q, m, j, w, rfl⟩ := C.axisCircles_iff.mp d
   have t': p ≠ q := fun e => disjoint_left.mp l y (e ▸ ⟨_, puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes j w)), rfl⟩)
   exact (o q m j (Or.inl t') w).eq_of_nhds

 have x : IsCompact (range g) := isCompact_range (continuousOn_univ.mp (C.generatingCircle_embeddingOn i r).cont)
 have y : Disjoint R (range g) := l.mono_right (by rintro _ ⟨h, rfl⟩; exact
     ⟨_, puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes _ h)), rfl⟩)
 obtain ⟨D, F, G⟩ := glue_germs (f := a) (g := b)
   (k.prod (isCompact_singleton (x := (0 : ℂ)))) (x.prod (isCompact_singleton (x := (0 : ℂ))))
   (fun _ j => (disjoint_left.mp y j.1.1 j.2.1).elim)
 let A := fun z (v : z ∈ R) => F.filter_mono (nhds_le_nhdsSet (show (z, 0) ∈ _ from ⟨v, rfl⟩))
 let B := fun v => G.filter_mono (nhds_le_nhdsSet (show (g v, 0) ∈ _
       from ⟨mem_range_self _, rfl⟩))

 have q : HomotopicOn U (frameTransition D a) (R ∪ range g) (isomorphismLocus _ _) := by
   apply HomotopicOn.disj k x y
   · exact ((HomotopicOn.refl (f := fun _ => 1) continuousOn_const (fun _ _ => iso_one _))).congrNear
         (fun _ g => E g) fun _ i => (frameTransition_congr_left (A _ i) a).trans ((h _).frameTransition_self)
   have pg := C.generatingCircle_embeddingOn i r
   rw [←z, show planeRotation ∘ u ∘ C.generatingCircle p r = U ∘ g from rfl] at e
   rw [←image_univ]
   have ⟨inv, m, l⟩ := invFunOn_spec isCompact_univ pg.cont pg.injOn
   refine (e.swap.front inv m).congrNear (fun x i => congr_arg U (l i))
       (fun x i => (congr_arg (frameTransition D a) (l i)).trans (frameTransition_congr_left (B _) a))

 have o :∀ u ∈ R ∪ range g, ThickeningAt D f u := by
   rintro _ (w|⟨j, rfl⟩)
   · exact (h _).congrNear (A _ w)
   exact (c j).congrNear (B j)

 obtain ⟨_, T, Q⟩ := HomotopicOn.extend isCompact_univ (k.union x)
     (show ContinuousOn U univ from fun _ _ => ((d _).thenComp (planeRotation_smoothAt _)).continuousAt.continuousWithinAt) isomorphismLocus_open (v := fun _ _ => planeRotation_invertible _) (fun _ _ => rfl) q
 obtain ⟨w, I, Y, _⟩ := thickeningAt_extend isCompact_univ (k.union x) (fun x _ => h x) o T.swap.cont
     T.swap.maps (Q.mono inter_subset_right)
 exact ⟨w, fun v => I v trivial, fun v i => (Y _ <| Or.inl i).trans (A _ i),
   fun y => (Y _ (Or.inr (mem_range_self _))).trans (B y)⟩

lemma prescribe_up_to_frame_change
    (h :∀ v, ThickeningAt a f v)
    (i : p ∈ C.sites) (r : TorusFactor)
    (c :∀ v, ThickeningAt b f (C.generatingCircle p r v))
    (k : IsCompact R) (n : R ⊆ C.sphereInclusion '' C.sphereChartSource ∪ C.axisCircles)
    (l : Disjoint R (C.torusInclusion p '' torusChartSource)) :
    ∃M∈({1,Complex.conjCLE.toContinuousLinearMap}:Set (ℂ→L[ℝ] ℂ)),∃w:C.ambientSurface × ℂ→complexTwoSpace,
      (∀ v, ThickeningAt w f v) ∧
      (∀v∈R, w=ᶠ[𝓝 (v,0)]a)∧
      ∀v,w=ᶠ[𝓝 (C.generatingCircle p r v,0)] changeNormalFrame b (fun _=>M):=by
 rcases Int.units_eq_one_or (detSign (frameTransition b a (C.generatingCircle p r 1))) with e|e
 · exact ⟨1,.inl rfl, C.prescribe_normal_germs h i r c e k n l⟩
 refine ⟨_,.inr rfl, C.prescribe_normal_germs h i r
   (fun v => (c v).tilt (SmoothAt.const ..) ContinuousLinearMap.isInvertible_equiv) ?_ k n l⟩
 rw [← (c 1).frameTransition_comp (h _), (c 1).frameTransition_changeNormalFrame,
    detSign_comp ((c 1).invert (h _)) ContinuousLinearMap.isInvertible_equiv,
    e, detSign_conj, Int.units_mul_self]
end HandleSites

end DifferentialTopology.Handles

end

end

end OAI
