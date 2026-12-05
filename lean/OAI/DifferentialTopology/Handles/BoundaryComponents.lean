module

public import OAI.DifferentialTopology.Handles.RemoveBatch
public import OAI.DifferentialTopology.Handles.BasisChange
public import OAI.DifferentialTopology.Handles.Subfamilies

/-!
Homology classes of the attaching spheres span the middle group under the boundary hypotheses.
-/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y M : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]

omit [SmoothRetract Y] [CompactSpace Y] in
lemma TraceExtensionProperty.of_withCylinder {p : Trace X Y} {n}
    (a : TraceExtensionProperty n p.withCylinder) : TraceExtensionProperty n p := by
 obtain ⟨_, i, j, c, d, rfl⟩ := exists_representative p
 obtain ⟨_, _, _, m⟩ := exists_compactPushout (cylinderSlice_continuousInjection X 1) c
 unfold Trace.withCylinder cylinderTrace at a
 rw [compose_via_pushout m] at a
 obtain ⟨f, u,-, e⟩ := m.paste (c.continuous.comp continuous_fst) continuous_id (fun _ => rfl)
 exact TraceExtensionProperty.mk _ _ (a.extension_of_trace.of_retraction m.rightInjection.continuous u e)

variable {I J : Type}
abbrev attachingRegion32 := attachingRegion (euclidean 3) (euclidean 2)

variable [Fintype I] {l : UniformAttachingMaps I 3 2 M}

omit [CompactSpace M] [Fintype I] in
lemma attachment_class_formula (a : AdmissibleAttachingMaps l)
    (i : I) (z : reducedH₂ attachingRegion32) :
 inducedMapH₂ (fun x => attachingMap l ⟨i, x⟩) z =
    sphereHomologyEquiv (inducedMapH₂ Prod.fst z) • sphereClass (coreSphere l i) := by
 let p (t : timeParameter × attachingRegion32) : indexedCopies I attachingRegion32 :=
   ⟨i, t.2.1, ⟨(1-t.1.val) • t.2.2.val, by
     rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by simpa using t.1.prop.2)]
     exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (by simpa using t.1.prop.1)) (unitDisk.le _)⟩⟩
 have j := homotopicOn_of_unitInterval (f := fun x => attachingMap l ⟨i, x⟩)
   (g := coreSphere l i ∘ Prod.fst)
   (a.continuousInjection.continuous.comp (show Continuous p by unfold p; exact continuous_sigmaMk.comp (by fun_prop)))
   (fun x => congr_arg _ (show p (0, x) = ⟨i, x⟩ by simp [p]))
   (by intro x; change l i (_, _) = l i (_, _); simp [p])
 rw [inducedMapH₂_homotopicOn j,←inducedMapH₂_comp continuous_fst (continuous_iff_continuousAt.mpr
      fun x => (a.core_smoothAt i x).continuousAt), sphereClass_all]

omit [CompactSpace M] in
lemma AdmissibleAttachingMaps.attachment_class_formula [Nonempty M]
    (a : AdmissibleAttachingMaps l) (d : SphereExtensionProperty M 1)
   (x) :
   ∃ q : I → ℤ, inducedMapH₂ (attachingMap l) x = ∑ i, q i • sphereClass (coreSphere l i) := by
 obtain ⟨z⟩ := unitEuclideanSphere_ne (n := 3) (by decide)
 have c := inducedMap_sigma_eq_sum (D := attachingRegion32) d a.continuousInjection.continuous (z, 0) x
 simp_rw [Handles.attachment_class_formula a] at c
 exact ⟨_, c⟩

lemma before_attachingRegion {U : CompactHausdorff} {W : CompactHausdorff}
    {c : attachingRegions (constantIndex I 3) (constantIndex I 2) → U}
    {m : U → W} {t}
    (p : CompactPushout c (attachingFaces (constantIndex I 3) (constantIndex I 2)) m t)
    {x} (e : inducedMapH₂ m x = 0) :
 ∃ y, inducedMapH₂ c y = x := by
 let D := handleBlock (euclidean 3) (euclidean 2)
 have := unitEuclideanSphere_ne (n := 3) (by decide)
 let r (z : indexedCopies I D) : indexedCopies I attachingRegion32 := ⟨z.fst, radialDirection z.snd.1.val, z.snd.2⟩
 refine p.kernel_supported_on_attachment (r := r) (fun ⟨i, x, y⟩ => by
    change (⟨i, radialDirection x.val, y⟩ : indexedCopies I attachingRegion32) = _
    rw [radialDirection_at x]) ?_ e
 rintro ⟨i, x, y⟩
 change ∀ᶠz in 𝓝 (Sigma.mk i (attachingFace (x,y))), ContinuousAt r z
 rw [←IsOpenEmbedding.sigmaMk.map_nhds_eq, eventually_map]
 have b : Continuous (fun z : D => z.1.val) := continuous_subtype_val.comp continuous_fst
 filter_upwards [b.continuousAt.eventually (eventually_ne_nhds x.ne)] with z h
 rw [ContinuousAt, ← (IsOpenEmbedding.sigmaMk (σ := fun _ : I => D)).map_nhds_eq z, tendsto_map'_iff]
 exact continuous_sigmaMk.continuousAt.comp
    ((((SmoothAt.radialDirection_smoothAt h).continuousAt.comp (f := fun z : D => z.1.val) b.continuousAt).prodMk continuous_snd.continuousAt))

omit [CompactSpace Y] in
theorem span_of_attaching_classes [Fintype J] [Nonempty M]
   {p : UniformAttachingMaps J 3 2 M}
   {f : UniformAttachingMaps I 2 3 X} {g : UniformAttachingMaps J 2 3 Y}
   {u : M → X} {v : M → Y}
   (d : SphereExtensionProperty M 1)
   (a : FramedSurgery l f u) (b : FramedSurgery p g v)
   (w : TraceExtensionProperty 3 (a.trace.withCylinder.reverse •• b.trace.withCylinder))
   {q : twoSphere → M} (c : Continuous q) :
   ∃ (t : I → ℤ) (s : J → ℤ),
    sphereClass q = (∑ i, t i • sphereClass (coreSphere l i)) +
       ∑ j, s j • sphereClass (coreSphere p j) := by
 obtain ⟨A, m, _, _, i, i', _, e⟩ := a.isSurgeryTrace
 obtain ⟨B, n, _, _, j, j', _, r⟩ := b.isSurgeryTrace
 obtain ⟨D, k, z, h⟩ := exists_compactPushout i.leftInjection j.leftInjection
 rw [a.commutesWithCylinder.reverse_withCylinder,← a.commutesWithCylinder.rev.mul_withCylinder] at w
 have y := w.of_withCylinder
 rw [← e,← r, reverse_trace, compose_via_pushout h] at y
 let t := (z ∘ n) ∘ q
 have w₀ := sphereClass_fills (y.extension_of_trace t (h.rightInjection.continuous.comp (j.leftInjection.continuous.comp c)))
 obtain ⟨x, x'⟩ := before_attachingRegion (U := B) (W := D) (i.paste_pushouts h.swap)
    ((sphereClass_join (j.leftInjection.continuous.comp c) h.rightInjection.continuous).trans w₀)
 rw [←inducedMapH₂_comp i.leftInterface.continuous j.leftInjection.continuous,←sphereClass_join c j.leftInjection.continuous] at x'
 obtain ⟨y, z'⟩ := before_attachingRegion (U := compactHausdorff M) (W := B) j (x := sphereClass q - inducedMapH₂ (attachingMap l) x)
      (by erw [map_sub, x', sub_self])
 obtain ⟨v, v'⟩ := a.sourceAdmissible.attachment_class_formula d x
 obtain ⟨w, w'⟩ := b.sourceAdmissible.attachment_class_formula d y
 refine ⟨v, w,?_⟩
 erw [← v',←w', z', add_sub_cancel]

end DifferentialTopology.Handles

end

end

end OAI
