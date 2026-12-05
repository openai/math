module

public import OAI.DifferentialTopology.Handles.LocalNormalization

namespace OAI

@[expose] public section

/-! Normalization of a geometrically cancelling pair. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {M X Y : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
variable {p q : ℕ} {I : Type} [Finite I]
 {f : UniformAttachingMaps I (q+1) p M} {g : UniformAttachingMaps I (p+1) q M}
variable {fx : UniformAttachingMaps I p (q+1) X} {gy : UniformAttachingMaps I q (p+1) Y}
 {u : M → X} {v : M → Y}

structure GeometricCancellation (f : UniformAttachingMaps I (q+1) p M)
    (g : UniformAttachingMaps I (p+1) q M)
    (k : M ≃ₜ M) (l : I → unitEuclideanSphere (q+1)) (r : I → unitEuclideanSphere (p+1)) : Prop where
  transverse : ∀ i, TransverseAt (coreSphere f i) (coreSphere g i) (l i) (r i)
  stationaryNear : ∀ i, ⇑k =ᶠ[𝓝 (coreSphere f i (l i))] id
  uniqueIntersections : ∀ i j y x, coreSphere f i y = k (coreSphere g j x) → i = j ∧ y = l i ∧ x = r j

variable {k : M ≃ₜ M}

def NormalizedCancellation (p q : ℕ) (I : Type) [Finite I] (k : M ≃ₜ M)
    (a : Trace M X) (b : Trace M Y) :=
  ∃ (f : UniformAttachingMaps I (q+1) p M) (g : UniformAttachingMaps I (p+1) q M),
    (∀ᶠ s in 𝓝 0, FramedNormalForm f (mapAttachingFamily k g) s) ∧
    ∃ fx gy u v, ∃ r : FramedSurgery f fx u, ∃ t : FramedSurgery g gy v,
      r.trace.withCylinder = a ∧ t.trace.withCylinder = b

lemma normalize_at_poles
    (h : GeometricCancellation f g k (fun _ => pole q) (fun _ => pole p))
    (a : FramedSurgery f fx u) (b : FramedSurgery g gy v) :
    NormalizedCancellation p q I k a.trace.withCylinder b.trace.withCylinder := by
  have n := size_unitSphere (pole p); rw [euclidean_rank] at n
  choose t c d m using fun i => (h.transverse i).exists_product_chart (by
    rw [← (a.sourceAdmissible.thickening i (pole q)).same, euclidean_rank, show constantIndex I p i = p from rfl]; omega)
  have l i : ThickeningAt (t i ∘ entryMap) (coreSphere f i) (pole q) := by
    have j : LocalDiffeoAt entryMap (pole q, (0 : euclidean p)) :=
      (InverseGerms.identity _).localDiffeoAt.prodMap ((splitLastAxis p).inverseGerms_stereographic _).localDiffeoAt
    refine ⟨j.join (by simpa [entryMap] using c i),?_⟩
    exact Eventually.of_forall fun x => by simp [entryMap]; exact d i x
  have r i : ThickeningAt (t i ∘ exitMap) (coreSphere g i) (pole p) := by
    have j : LocalDiffeoAt exitMap (pole p, (0 : euclidean q)) :=
      (((InverseGerms.identity _).localDiffeoAt.prodMap ((splitLastAxis q).inverseGerms_stereographic _).localDiffeoAt).join (inverseGerms_fn _).localDiffeoAt)
    refine ⟨j.join (by simpa [exitMap] using c i),?_⟩
    exact Eventually.of_forall fun x => by simp [exitMap]; exact m i x
  obtain ⟨f', _, _, j, aj, ej, rj⟩ := a.adjust_germs (fun _ => pole q) l
  obtain ⟨g', _, _, w, aw, ew, rw'⟩ := b.adjust_germs (fun _ => pole p) r
  refine ⟨f', g', eventually_framedNormalForm (c := t) ?_ ?_ ?_ c rj ?_, _, _, _, _, j, w, aj, aw⟩
  · exact fun i z => k.continuous.continuousAt.comp ((w.sourceAdmissible.thickening i z).smoothAt.continuousAt)
  · exact fun i z => (j.sourceAdmissible.thickening i z).smoothAt.continuousAt
  · intro i j y x u
    change _ = k (coreSphere g' j x) at u
    rw [ej, ew] at u
    exact h.uniqueIntersections i j y x u
  · intro i
    refine EventuallyEq.trans ?_ (rw' i)
    have u := h.stationaryNear i
    rw [(h.transverse i).sameImage,← ew] at u
    exact (w.sourceAdmissible.thickening i (pole p)).smoothAt.continuousAt.eventually u

lemma sphereIsometry_injective
    {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) :
    Injective (sphereIsometry e) := fun _ _ h => Subtype.ext (e.injective (congr_arg Subtype.val h))

variable {l : I → unitEuclideanSphere (q+1)} {r : I → unitEuclideanSphere (p+1)}

lemma GeometricCancellation.normalize_pair
    (h : GeometricCancellation f g k l r) (a : FramedSurgery f fx u) (b : FramedSurgery g gy v) :
    NormalizedCancellation p q I k a.trace.withCylinder b.trace.withCylinder := by
  obtain ⟨t, d, c⟩ := a.match_by_isometries (fun _ => pole q) l
  obtain ⟨w, m, n⟩ := b.match_by_isometries (fun _ => pole p) r
  dsimp only at c n
  rw [← c,← n]
  apply normalize_at_poles
  refine ⟨fun i => ?_, fun i => ?_, fun i j y x e => ?_⟩
  · have s := (inverseGerms_sphereIsometry (t i) (pole q))
    have u := (inverseGerms_sphereIsometry (w i) (pole p))
    have z := h.transverse i
    rw [← d,← m] at z
    exact ((z.front s.smoothAt s.localDiffeoAt.surjectiveDifferential).swap.front u.smoothAt u.localDiffeoAt.surjectiveDifferential).swap
  · have z := h.stationaryNear i
    rw [← d] at z
    exact z
  · obtain ⟨eq, v, s⟩ := h.uniqueIntersections i j (sphereIsometry (t i) y) (sphereIsometry (w j) x) e
    rw [← d] at v; rw [← m] at s
    exact ⟨eq, sphereIsometry_injective _ v, sphereIsometry_injective _ s⟩

omit [SmoothRetract Y] [CompactSpace Y] in
lemma withCylinder_seam {r : Trace X M} {s : Trace M Y}
    (a : CommutesWithCylinder r) (k : M ≃ₜ M) :
    (r •• homeomorphTrace k •• s).withCylinder = r.withCylinder •• homeomorphTrace k •• s.withCylinder := by
  rw [a.mul_withCylinder, show (homeomorphTrace k •• s).withCylinder = cylinderTrace _ •• homeomorphTrace k •• s from rfl,← trace_assoc (cylinderTrace _), cylinderTrace_homeomorphTrace, trace_assoc (homeomorphTrace k)]; rfl

/--
Simultaneous topological cancellation preserves the trace even with a change of gluing at the
middle level.
-/
lemma GeometricCancellation.cancels_top [Nonempty M]
    (h : GeometricCancellation f g k l r)
    (a : FramedSurgery f fx u) (b : FramedSurgery g gy v) :
    ∃ e : X ≃ₜ Y, a.trace.withCylinder.reverse •• homeomorphTrace k.symm •• b.trace.withCylinder = (homeomorphTrace e).withCylinder := by
  obtain ⟨f, g, F, _, _, _, _, c, d, ch, dh⟩ := h.normalize_pair a b
  obtain ⟨s, t, W⟩ := exists_scale F
  have w : AlignedAttachingMaps (resized s f) (mapAttachingFamily k (resized s g)) s :=
    FramedNormalForm.rescale_to_normal_form W ⟨t.1, le_rfl⟩
  obtain ⟨e, _, r⟩ := (w.trace t.1 (c.resize t) (d.resize t)).1
  rw [withCylinder_seam (c.resize t).commutesWithCylinder.rev,← (c.resize t).commutesWithCylinder.reverse_withCylinder,
    c.resize_withCylinder t, d.resize_withCylinder t, ch, dh] at r
  exact ⟨_, r⟩

end DifferentialTopology.Handles

end

end

end OAI
