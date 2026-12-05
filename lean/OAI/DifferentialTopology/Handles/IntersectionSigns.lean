module

public import OAI.DifferentialTopology.Handles.NormalCollapse
public import OAI.DifferentialTopology.ExtendOrientation

namespace OAI

@[expose] public section

/-! Conventions for intersection signs. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

/-- Reference. -/
abbrev planePair := euclidean 2 × euclidean 2
abbrev attachmentOrientation := sphereOrientation.prod (Orientation.std (euclidean 2))
abbrev productOrientation := sphereOrientation.prod sphereOrientation

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]

variable {I : Type} [Finite I] {l : FramedTwoSpheres I M} {i : I} {d : M → twoSphere}

def attachmentSign (b : Orientation M planePair) (l : FramedTwoSpheres I M) (i : I) :=
   orientationSign attachmentOrientation b (l i) (north, 0)

omit [CompactSpace M] [Finite I] in
lemma AdmissibleAttachingMaps.attachmentSign_core (a : AdmissibleAttachingMaps l)
    (x : twoSphere) (b : Orientation M planePair) :
    orientationSign attachmentOrientation b (l i) (x, 0) = attachmentSign b l i := by
 have := connected_unitSphere (E := euclidean 3) (by simp)
 exact orientationSign_constant_on attachmentOrientation b
    (isPreconnected_univ.prod (isPreconnected_singleton (x := (0 : euclidean 2))))
    (by
       rintro ⟨z, v⟩ ⟨-, (_ : v ∈ _)⟩
       exact a.localDiffeoAt i _ (by simp_all))
    ⟨trivial, rfl⟩ ⟨trivial, rfl⟩

variable {x y : twoSphere}

lemma smoothAt_proj_north : SmoothAt (splitLastAxis 2).projection north :=
   (splitLastAxis 2).smoothAt_projection north_ne_south

omit [CompactSpace M] [Finite I] in
lemma NormalCollapse.differential_normalCollapse
    (m : NormalCollapse l i d) (a : AdmissibleAttachingMaps l) (x : twoSphere) :
    normalCoordinate (l i) x = differential ((splitLastAxis 2).projection ∘ d) (l i (x, 0)) := by
 obtain ⟨p, v⟩ := (a.thickening i x).localDiffeoAt.inverseGerms
 have e := (m.normalForm x).comp_tendsto
    (show Tendsto p (𝓝 (l i (x, 0))) (𝓝 (x, 0)) from by have h := v.inverseSmoothAt.continuousAt.tendsto; rwa [v.leftInverse_apply] at h)
 have h : ((splitLastAxis 2).projection ∘ d) =ᶠ[𝓝 (l i (x,0))] Prod.snd ∘ p :=
   v.rightInverseNear.symm.fun_comp ((splitLastAxis 2).projection ∘ d) |>.trans <| (e.fun_comp (splitLastAxis 2).projection).trans
      (Eventually.of_forall fun _ => (splitLastAxis 2).projection_stereographic _)
 refine ContinuousLinearMap.ext fun z => ?_
 rw [normalCoordinate_eq, v.inverseDifferential_eq, differential_congrNear h]
 rw [differential_apply_comp v.inverseSmoothAt (SmoothAt.snd _)]; simp [differentialProc, tangentProjection_eq_id]

omit [CompactSpace M] [Finite I] in
lemma NormalCollapse.relativeSign_eq_one
    {j : twoSphere × euclidean 2 → M}
    (m : NormalCollapse l i d) (a : AdmissibleAttachingMaps l)
    (r : ThickeningAt j (DifferentialTopology.Handles.coreSphere l i) x)
    (t : (fun z => d (j (x,z)))=ᶠ[𝓝 (0:euclidean 2)] (splitLastAxis 2).stereographic) :
    frameTransition j (l i) x = 1 := by
 have p : SmoothAt ((splitLastAxis 2).projection ∘ d) (l i (x, 0)) :=
    (m.submersion_at_core a x).1.thenComp (by rw [m.core_maps_to_north]; exact smoothAt_proj_north)
 have e := (t.fun_comp (splitLastAxis 2).projection).trans
    (show _=ᶠ[𝓝 (0:euclidean 2)] id from Eventually.of_forall fun _ => (splitLastAxis 2).projection_stereographic _)
 refine ContinuousLinearMap.ext fun v => ?_
 rw [frameTransition_eq, m.differential_normalCollapse a _]
 -- distinguish j x at 0
 have d := differential_apply_comp r.smoothAt.right (show SmoothAt ((splitLastAxis 2).projection ∘ d) (j (x, 0)) from by rw [r.apply_zero]; exact p) v
 change differential _ _ _ = differential _ (j (x, 0)) (verticalDifferential j x v) at d
 rw [r.apply_zero] at d
 exact d.symm.trans ((congr_arg (· v) (differential_congrNear e)).trans (tangentProjection_apply_vector ..))

lemma exists_oriented_inverse {k : twoSphere → twoSphere} {y : twoSphere}
    (a : LocalDiffeoAt k y) (v : k y = north) :
    ∃ s : euclidean 2 → twoSphere, LocalDiffeoAt s 0 ∧ s 0 = y ∧
       orientationSign (.std _) sphereOrientation s 0 = localSign k y ∧
       k ∘ s=ᶠ[𝓝 (0:euclidean 2)] (splitLastAxis 2).stereographic := by
 obtain ⟨r, w⟩ := a.inverseGerms
 let p := splitLastAxis 2
 have b := (p.inverseGerms_stereographic 0).localDiffeoAt
 let s := r ∘ p.stereographic
 have t : s 0 = y := by rw [show s 0 = r (p.stereographic 0) from rfl, p.zero_stereographic]; exact (congr_arg r v.symm).trans w.leftInverse_apply
 have m : k ∘ s=ᶠ[𝓝 0] p.stereographic :=
    w.rightInverseNear.comp_tendsto (g := p.stereographic) (by rw [show k y = p.stereographic 0 from v.trans p.zero_stereographic.symm]; exact b.smoothAt.continuousAt)
 have n := b.join (show LocalDiffeoAt r (p.stereographic 0) from by rw [p.zero_stereographic]; exact (show LocalDiffeoAt r north from v ▸ w.flip.localDiffeoAt))
 refine ⟨_, n, t,?_, m⟩
 have z := orientationSign_join (.std _) sphereOrientation sphereOrientation n (t.symm ▸ a)
 change orientationSign _ _ (k ∘ s) _ = orientationSign _ _ s 0 * orientationSign _ _ k (s 0) at z
 rw [orientationSign_congrNear _ _ m, p.orientationSign_stereographic, t] at z
 exact mul_right_cancel (z.symm.trans (Int.units_mul_self _).symm)

omit [CompactSpace M] [Finite I] in
lemma NormalCollapse.intersectionSign_eq_product
    (m : NormalCollapse l i d) (a : AdmissibleAttachingMaps l)
    (b : Orientation M planePair)
    {g : twoSphere → M} {p : twoSphere × twoSphere → M}
    (u : TransverseAt g (DifferentialTopology.Handles.coreSphere l i) y x)
    (k : LocalDiffeoAt p (x, y))
    (f : ∀ z, p (z, y) = l i (z, 0))
    (h : ∀ z, p (x, z) = g z) :
    orientationSign productOrientation b p (x, y) = attachmentSign b l i * localSign (d ∘ g) y := by
 obtain ⟨s, t, e, w, j⟩ := exists_oriented_inverse (m.localDiffeoAt a u)
    ((congr_arg d u.sameImage).trans (m.core_maps_to_north x))
 let q := Prod.map (id : twoSphere → twoSphere) s
 have r : q (x, 0) = (x, y) := Prod.ext rfl e
 have n : LocalDiffeoAt q (x, 0) := (LocalDiffeoAt.id x).prodMap t
 have c : ThickeningAt (p ∘ q) (DifferentialTopology.Handles.coreSphere l i) x :=
    ⟨n.join (r.symm ▸ k), Eventually.of_forall fun z => by simp [q, e, f]⟩
 have m := m.relativeSign_eq_one a c
    (EventuallyEq.trans (Eventually.of_forall fun z => congr_arg d (h (s z))) j)
 have z := orientationSign_frameTransition attachmentOrientation b c (a.thickening i x)
 rw [orientationSign_join attachmentOrientation productOrientation b n (r.symm ▸ k), r, m, detSign_one, mul_one, a.attachmentSign_core] at z

 unfold attachmentOrientation productOrientation q at z
 rw [orientationSign_prod _ _ _ _ (LocalDiffeoAt.id _) t, orientationSign_id, w, one_mul, mul_comm] at z
 rw [←z, mul_assoc, Int.units_mul_self, mul_one]

variable {Y : Type}
 [TopologicalSpace Y] [SmoothRetract Y]

omit [CompactSpace M] in
lemma FramedSurgery.exists_productOrientation
 {f : UniformAttachingMaps I 2 3 Y} {u : M → Y}
 (h : HasDimension M 4)
 {v : unitEuclideanSphere 5 → Y} (cv : IsDiffeomorphism v)
 (a : FramedSurgery l f u) :
 Nonempty (Orientation M planePair) := by
 let p : euclidean 5 ≃L[ℝ] planePair × ℝ :=
      .ofFinrankEq (by simp [planePair, finrank_prod])
 have s : HasDimension M (finrank ℝ planePair) := by
    rw [show finrank ℝ planePair = 4 by simp [planePair]]
    exact h
 exact a.sourceAdmissible.parametrizedDimension.extends_orientation (by simp [planePair]) s (outward p)
    (f := cv.toHomeomorph.symm ∘ u) (fun x w => (a.diffeoOn.localDiffeoAt _ w).join
         ((IsDiffeomorphism.symm (g := cv.toHomeomorph) cv).localDiffeoAt _))

omit [CompactSpace M] [Finite I] in
lemma FramedSurgery.exists_exterior_chart [Nonempty I]
 {f : UniformAttachingMaps I 2 3 Y} {u : M → Y}
 {v : unitEuclideanSphere 5 → Y} (cv : IsDiffeomorphism v)
 (a : FramedSurgery l f u) :
 ∃ p : M → euclidean 4, DiffeoOn p (openExterior l) := by
 obtain ⟨i⟩ := ‹Nonempty I›
 obtain ⟨x⟩ := unitEuclideanSphere_ne (n := 2) (by decide)
 have s := IsDiffeomorphism.symm (g := cv.toHomeomorph) cv
 obtain ⟨q, h⟩ := (splitLastAxis 4).exists_pole (cv.toHomeomorph.symm (coreSphere f i x))
 let p := q.reflect
 have w : DiffeoOn p.projection ({q.pole}ᶜ) :=
   ⟨fun u t => p.localDiffeoAt_projection (by simpa [p] using t), fun u b v c e =>
      (p.stereographic_projection (by simpa [p] using b)).symm.trans
       ((congr_arg _ e).trans (p.stereographic_projection (by simpa [p] using c)))⟩
 exact ⟨_, a.diffeoOn.join ((s.diffeoOn (openExterior f)).join w
    (fun y t k => t <|
       (cv.toHomeomorph.symm.injective (k.trans h)).symm ▸ mem_coreImages f i x))
     a.maps⟩

end DifferentialTopology.Handles

end

end

end OAI
