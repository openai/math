module

public import OAI.DifferentialTopology.Handles.MoveSphere

/-! Transforming the homology generators represented by attaching spheres. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]

variable {I J : Type} [Finite I] [Finite J]
  {l : UniformAttachingMaps I 2 3 Y} {p : FramedTwoSpheres J Y}
  {i : I} {j : J}

variable {L : FramedTwoSpheres I X}

omit [CompactSpace X] [Finite I] in
lemma AdmissibleAttachingMaps.sphereClass_parallel_core (a : AdmissibleAttachingMaps L)
    (r : ℝ) (w : r ∈ Ioc (0 : ℝ) 1) (i : I) (v : unitEuclideanSphere 2) :
   sphereClass (fun x => L i (radialCoordinates x v r)) = sphereClass (coreSphere L i) := by
 have q : HomotopicOn (coreSphere L i) (fun x => L i (radialCoordinates x v r)) univ univ := by
    let s : ℝ×twoSphere → attachingChartDomain 3 2 := fun p => (p.2, p.1 • (r • v.val))
    have h : MapsTo s (timeInterval ×ˢ univ) (closedAttachingDomain 3 2) := by
      intro z n
      change ‖z.1 • (r • v.val)‖ ≤ 1
      rw[norm_smul, norm_smul, unitSphere.unit, mul_one, Real.norm_of_nonneg n.1.1, Real.norm_of_nonneg w.1.le]
      exact (mul_le_of_le_one_left w.1.le n.1.2).trans w.2
    exact ⟨L i ∘ s, (a.closedAttachingDomain_diffeoOn i).cont.comp (by unfold s; fun_prop) h,
       mapsTo_univ _ _, fun x _ => by simp[s, coreSphere],
       fun x _ => by simp [s, radialCoordinates], by simp⟩
 exact congr_arg (· sphereGenerator) (inducedMapH₂_homotopicOn q.swap)

variable {d:Y→X}{e:Y ≃ₜ Y}{R:ℝ}{H:euclideanThree→Y}
omit [Finite I] [Finite J] [CompactSpace X] [CompactSpace Y] in
lemma AmbientSlide.sphereClass_slide (s : AmbientSlide l i p j e R H) (a : FramedSurgery l L d) :
    sphereClass (d ∘ ⇑e ∘ coreSphere p j) =
    sphereClass (d ∘ coreSphere p j) + sphereClass (coreSphere L i) := by

 have h : InteriorPuncture 1 R outerPole := ⟨one_pos, by simp, by simpa using s.radiusBound⟩
 have u : sphericalShell 1 R ∈ 𝓝 outerPole := continuous_norm.continuousAt.preimage_mem_nhds
      (Icc_mem_nhds h.inner_lt_norm h.norm_lt_outer)
 obtain ⟨r, w, y⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem s.motionRule u)
 have t := lt_min w (show (0 : ℝ)<1 from one_pos)
 have k := closedBall_subset_closedBall (min_le_left r 1) (x := outerPole)
 have m := h.sphereClass_sub_eq_meridian t ((k.trans y).trans inter_subset_right)
           (a.diffeoOn.cont.comp (s.continuousOn.mono sdiff_subset) s.avoids)
 have n : min r 1 ∈ Ioc (0 : ℝ) 1 := ⟨t, min_le_right _ _⟩
 have r': (fun x => (d ∘ H) (outerPole+sphereOfRadius (min r 1) x)) =
            (fun x => L i (radialCoordinates x circlePole (min r 1))) := by
   funext x
   have x1 := (y (k (show outerPole + sphereOfRadius (min r 1) x ∈ _ by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_twoSphere _ t]))).1
   simp only [mem_ofPred_eq] at x1
   rw [comp_apply, x1, add_sub_cancel_left]
   exact a.switchesRadialCoordinates i circlePole x n
 rw [Function.comp_assoc, Function.comp_assoc, s.initial, s.final, r',
    a.targetAdmissible.sphereClass_parallel_core _ n _ _] at m
 exact (sub_eq_iff_eq_add'.1 m)

variable {P : FramedTwoSpheres J X}

def TwoAttachmentTrace (s : Trace X Y) (f : FramedTwoSpheres I X) (z : FramedTwoSpheres J X) :=
   ∃ (g : UniformAttachingMaps I 2 3 Y) (l : UniformAttachingMaps J 2 3 Y),∃ (c : X → Y),
     ∃ a : FramedSurgery (sumAttachingMaps f z) (sumAttachingMaps g l) c, s = a.trace.withCylinder

def sumIndexIsometry (n:ℕ) (z:I⊕J) : euclidean
    ((constantIndex I n ✣ constantIndex J n) z) ≃ₗᵢ[ℝ] euclidean n :=
   match z with
   | .inl _ => LinearIsometryEquiv.refl _ _
   | .inr _ => LinearIsometryEquiv.refl _ _

def combineSphereFamilies (L : FramedTwoSpheres I X) (P : FramedTwoSpheres J X) :
    FramedTwoSpheres (I⊕J) X :=
 fun t =>@Sum.elim I J (attachingChartDomain 3 2 → X) L P t

omit [CompactSpace Y] in
lemma TwoAttachmentTrace.trace_withCylinder (r : AttachingMaps (constantIndex I 3 ✣ constantIndex J 3)
      (constantIndex I 2 ✣ constantIndex J 2) X)
    (t : AttachingMaps (constantIndex I 2 ✣ constantIndex J 2) (constantIndex I 3 ✣ constantIndex J 3) Y)
    (c : X → Y) (a : FramedSurgery r t c) : TwoAttachmentTrace a.trace.withCylinder (leftFamily r) (rightFamily r) := by
   revert a
   rw[rewrite_sumAttachingMaps r, rewrite_sumAttachingMaps t]
   exact fun a => ⟨_, _, _, a, rfl⟩

lemma TwoAttachmentTrace.iff_realizesAttachingSpheres {s : Trace X Y} :
   TwoAttachmentTrace s L P ↔ RealizesAttachingSpheres s (J := I⊕J) (combineSphereFamilies L P) := by
 constructor
 · rintro ⟨g, h, c, b, rfl⟩
   have T := b.reframe (e :=.refl _) (k' := constantIndex (I⊕J) 3) (h' := constantIndex (I⊕J) 2)
      (fun z => (sumIndexIsometry 3 z).symm) (fun z => (sumIndexIsometry 2 z).symm)
   have y : RealizesAttachingSpheres b.trace.withCylinder _ := ⟨_, _, T, by erw[b.trace_reframe]⟩
   convert y using 1
   ext (x|x) <;>rfl
 · rintro ⟨g, c, b, rfl⟩
   have T := b.reframe (e :=.refl _) (k' := constantIndex I 3 ✣ constantIndex J 3)
      (h' := constantIndex I 2 ✣ constantIndex J 2)
      (sumIndexIsometry 3) (sumIndexIsometry 2)
   rw [←b.trace_reframe (e :=.refl _) (k' := constantIndex I 3 ✣ constantIndex J 3)
      (h' := constantIndex I 2 ✣ constantIndex J 2)
      (sumIndexIsometry 3) (sumIndexIsometry 2)]
   exact TwoAttachmentTrace.trace_withCylinder _ _ _ T
variable {Z : Type}
 [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z]

variable [Nonempty X][Nonempty Y] {c : X → Y} {s : Trace Y Z}
/-- Transport the two families of attaching spheres across the intermediate manifold. -/
lemma TwoAttachmentTrace.exists_transported_attachments (a : FramedSurgery L l c)
    (t : RealizesAttachingSpheres s p)
    (inv : LeftInvOn d c (openExterior L)) (b : FramedSurgery l L d)
    (h : Disjoint (coreImages p) (coreImages l)) :
    ∃ L' P', TwoAttachmentTrace (a.trace.withCylinder •• s) L' P' ∧
       coreSphere L' = coreSphere L ∧ ∀ j, coreSphere P' j = d ∘ coreSphere p j := by
 obtain ⟨z, h', n, rfl⟩ := t
 obtain ⟨r, m, k⟩ := exists_scale (a.targetAdmissible.disjoint_after_resizing n.sourceAdmissible h.symm)
 obtain ⟨_, _, g, j, _, e⟩ := (a.resize m).compose_independent (n.resize m) k
 have y : LeftInvOn d c (openExterior (resized r L)) := by simpa using inv
 refine ⟨_, _, ⟨_, _, _, g,?_⟩, resized_coreSphere _ _,?_⟩
 · rw[e, (a.resize m).commutesWithCylinder.mul_withCylinder, a.resize_withCylinder m, n.resize_withCylinder m]
 · intro q
   rw [← (j.swap (b.resize m) y).map_coreSphere, resized_coreSphere]

end DifferentialTopology.Handles

end

end

end OAI
