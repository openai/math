module

public import OAI.DifferentialTopology.Handles.CapEmbedding

namespace OAI

@[expose] public section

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
abbrev UniformAttachingMaps (I : Type) (p q : ℕ) :=
    AttachingMaps (constantIndex I p) (constantIndex I q)

variable {p q : ℕ} {I : Type} [Finite I]
 {f : UniformAttachingMaps I (q+1) p M} {g : UniformAttachingMaps I (p+1) q M}
variable {fx : UniformAttachingMaps I p (q+1) X} {gy : UniformAttachingMaps I q (p+1) Y}
 {u : M → X} {v : M → Y}

def AlignedAttachingMaps (f : UniformAttachingMaps I (q+1) p M)
    (g : UniformAttachingMaps I (p+1) q M) (s : ℝ) :=
  MatchesModel (attachingMap f) (attachingMap g) (stereographicCap (splitLastAxis p) s) (stereographicCap (splitLastAxis q) s)

def MatchesOnOverlap (f : UniformAttachingMaps I (q+1) p M) (g : UniformAttachingMaps I (p+1) q M)
    (u : M → X) (v : M → Y) (k : M ≃ₜ M) (e : X ≃ₜ Y) :=
  ∀ z, z ∈ closedExterior f → k.symm z ∈ closedExterior g → e (u z) = v (k.symm z)

variable {s : ℝ} {k : M ≃ₜ M}

lemma AlignedAttachingMaps.trace
    (h : AlignedAttachingMaps f (mapAttachingFamily k g) s) (d : 0 < s)
    (a : FramedSurgery f fx u) (b : FramedSurgery g gy v) :
    (∃ e, MatchesOnOverlap f g u v k e ∧ (a.trace.reverse •• homeomorphTrace k.symm •• b.trace).withCylinder = (homeomorphTrace e).withCylinder) ∧
    ∀ [Unique I], ∀ e, MatchesOnOverlap f g u v k e →
      (a.trace.reverse •• homeomorphTrace k.symm •• b.trace).withCylinder = (homeomorphTrace e).withCylinder := by
  obtain ⟨_, h₁⟩ := exists_compatibleCollar (show isEndpoint 0 from Or.inl rfl) (stereographicCap_compactPushout (splitLastAxis p) d)
  obtain ⟨_, h₂⟩ := exists_compatibleCollar (show isEndpoint 1 from Or.inr rfl) (stereographicCap_compactPushout (splitLastAxis q) d)
  let z (x : M) := gluedOnExterior g v (k.symm x)
  have c : IsSurgeryTrace (attachingMap (mapAttachingFamily k g)) (attachingMap gy) (attachingFaces _ _) (beltFaces _ _) z
      (homeomorphTrace k.symm •• b.trace) := by
    have e := b.isSurgeryTrace.iso k.symm (.refl Y) (.refl _) (.refl _) (.refl _)
      (l' := attachingMap (mapAttachingFamily k g)) (r' := attachingMap gy)
      (d := z)
      (by intro i; exact k.symm_apply_apply (attachingMap g i)) (fun _ => rfl)
      (f' := attachingFaces _ _) (g' := beltFaces _ _) (fun _ => rfl) (fun _ => rfl) (fun _ _ => .rfl)
    simpa using e
  have w : ∀ e, IdentifiesRelations (gluedOnExterior f u) z e ↔ MatchesOnOverlap f g u v k e :=
    fun e => ⟨fun c _ i j => c _ _ _ ⟨i, rfl⟩ ⟨j, rfl⟩, by
      rintro c _ _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact c _ i j⟩
  simpa only [w] using MatchesModel.trace h h₁ h₂ a.isSurgeryTrace c

def FramedNormalForm (f : UniformAttachingMaps I (q+1) p M) (g : UniformAttachingMaps I (p+1) q M)
    (s : ℝ) :=
  ∀ (i j : I) (x : unitEuclideanSphere (p+1)) (y : unitEuclideanSphere (q+1)) z w,
    ‖z‖ ≤ s → ‖w‖ ≤ s →
    (f i (y, z) = g j (x, w) ↔ i = j ∧ x = (splitLastAxis p).stereographic z ∧ y = (splitLastAxis q).stereographic w)

omit [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] [Finite I] in
lemma FramedNormalForm.normal_form
    (h : FramedNormalForm f g s)
    {i j}
    {z : attachingChartDomain (q+1) p}
    {w : attachingChartDomain (p+1) q}
    (u : ‖z.2‖ ≤ s) (v : ‖w.2‖ ≤ s) :
    f i z = g j w ↔
    i = j ∧ w.1 = (splitLastAxis p).stereographic z.2 ∧ z.1 = (splitLastAxis q).stereographic w.2 :=
  h _ _ _ _ _ _ u v

omit [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] [Finite I] in
lemma FramedNormalForm.rescale_to_normal_form {t}
    (h : FramedNormalForm f g s) (v : t ∈ Ioc 0 s) :
    AlignedAttachingMaps (resized t f) (resized t g) t := fun i j x y z w =>
  h i j x y (t • z.val) (t • w.val)
    (by rw [norm_smul, Real.norm_of_nonneg v.1.le]; nlinarith [z.le, v.1, v.2])
    (by rw [norm_smul, Real.norm_of_nonneg v.1.le]; nlinarith [w.le, v.1, v.2])

end DifferentialTopology.Handles

end

end

end OAI
