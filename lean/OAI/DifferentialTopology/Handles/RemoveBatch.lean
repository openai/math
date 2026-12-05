module

public import OAI.DifferentialTopology.Handles.PushOffThinSets

/-! Removing a batch of handle attachments from a trace with a disk extension property. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y Z W L : Type}
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
 [TopologicalSpace W] [CompactSpace W] [T2Space W]
 [TopologicalSpace L] [CompactSpace L] [T2Space L]

def TraceExtensionProperty (n : ℕ) (u : Trace X Y) : Prop :=
  ∃ (B : CompactHausdorff) (i : X → B) (j : Y → B) (a : ContinuousInjection i) (b : ContinuousInjection j),
    u = a.trace b ∧ SphereExtensionProperty B n

variable {i : X → W} {j : Y → W} {n : ℕ}
variable {u : Trace X Y} {v : Trace Y Z}

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
lemma TraceExtensionProperty.mk (a : ContinuousInjection i) (b : ContinuousInjection j)
    (h : SphereExtensionProperty W n) :
    TraceExtensionProperty n (a.trace b) := ⟨compactHausdorff W, i, j, a, b, rfl, h⟩

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
lemma TraceExtensionProperty.extension_of_trace {a : ContinuousInjection i}
    {b : ContinuousInjection j} (c : TraceExtensionProperty n (a.trace b)) :
    SphereExtensionProperty W n := by
  obtain ⟨R, _, _, _, _, t, h⟩ := c
  obtain ⟨e, _, _⟩ := trace_iff.mp t.symm
  exact h.of_homeomorph e

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
lemma TraceExtensionProperty.rev (c : TraceExtensionProperty n u) :
    TraceExtensionProperty n u.reverse := by
  obtain ⟨R, _, _, a, b, rfl, h⟩ := c
  exact TraceExtensionProperty.mk b a h

def TracePushOff (n : ℕ) (u : Trace X Y) :=
  ∃ (B : CompactHausdorff) (i : X → B) (j : Y → B) (a : ContinuousInjection i) (b : ContinuousInjection j),
    u = a.trace b ∧ RelativePushOff n i

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
lemma TracePushOff.mk (a : ContinuousInjection i) (b : ContinuousInjection j)
    (h : RelativePushOff n i) : TracePushOff n (a.trace b) :=
  ⟨compactHausdorff W, i, j, a, b, rfl, h⟩

omit [T2Space Y] [CompactSpace X] [T2Space X] [CompactSpace Z] [T2Space Z] in
lemma TracePushOff.mul (f : TracePushOff n u) (g : TracePushOff n v) :
    TracePushOff n (u •• v) := by
  obtain ⟨_, _, _, a, b, rfl, p⟩ := f
  obtain ⟨_, _, _, c, d, rfl, q⟩ := g
  obtain ⟨_, _, _, e⟩ := exists_compactPushout b c
  rw [compose_via_pushout e]
  exact TracePushOff.mk _ _ (p.comp (e.pushOff q))

omit [CompactSpace X] [T2Space X] [T2Space Y] [CompactSpace Z] [T2Space Z] in
lemma TracePushOff.of_composition (f : TracePushOff n v) (h : TraceExtensionProperty n (u •• v)) :
    TraceExtensionProperty n u := by
  obtain ⟨_, _, _, a, b, rfl⟩ := exists_representative u
  obtain ⟨_, _, _, c, d, rfl, q⟩ := f
  obtain ⟨_, _, _, e⟩ := exists_compactPushout b c
  rw [compose_via_pushout e] at h
  exact TraceExtensionProperty.mk _ _ (RelativePushOff.fill (e.pushOff q) e.leftInjection.continuous h.extension_of_trace)

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
lemma TracePushOff.fill (f : TracePushOff n u) (h : TraceExtensionProperty n u) :
    SphereExtensionProperty X n := by
  obtain ⟨_, _, _, a, b, rfl, p⟩ := f
  exact p.fill a.continuous h.extension_of_trace

omit [CompactSpace X] [T2Space X] [T2Space Y] [CompactSpace Z] [T2Space Z] in
lemma TraceExtensionProperty.extension_on_level (h : TraceExtensionProperty n (u •• v))
    (a : TracePushOff n u.reverse) (b : TracePushOff n v) :
    SphereExtensionProperty Y n :=
  a.fill (b.of_composition h).rev

lemma cylinderTrace_pushOff (n : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    TracePushOff n (cylinderTrace X) :=
  TracePushOff.mk _ _ (RelativePushOff.of_leftInverse continuous_fst fun _ => rfl)

-- uniform sigma
def interchangeFactors (Z : Type) (L : Type) (I : Type) [TopologicalSpace Z] [TopologicalSpace L] :
    Z × ((_:I) × L) ≃ₜ ((_:I) × (Z × L)) :=
  (Homeomorph.prodComm ..).trans
    (Homeomorph.sigmaProdDistrib.trans (sigmaHomeomorph fun _ => .prodComm ..))

lemma RelativePushOff.attachingFaces_pushOff {k d : ℕ} {I : Type} [Finite I]
    (p : n < k) :
    RelativePushOff n (attachingFaces (constantIndex I k) (constantIndex I d)) :=
  RelativePushOff.comp (RelativePushOff.of_homeomorph n (interchangeFactors (unitEuclideanSphere k) (unitEuclideanDisk d) I).symm)
    (RelativePushOff.comp (RelativePushOff.prod (RelativePushOff.sphereToDisk_pushOff p) ((_ : I) × unitEuclideanDisk d)) (RelativePushOff.of_homeomorph n (interchangeFactors (unitEuclideanDisk k) (unitEuclideanDisk d) I)))

variable {P Q : Type}
 [TopologicalSpace P] [SmoothRetract P] [CompactSpace P]
 [TopologicalSpace Q] [SmoothRetract Q] [CompactSpace Q]

omit [CompactSpace Q] in
lemma SurgeryBatch.pushOff_of_index_lt {k : ℕ} {v : Trace P Q} (b : SurgeryBatch k v)
    (p : n < k) :
    TracePushOff n v := by
  obtain ⟨I, _, _, _, _, a, rfl⟩ := b
  apply (cylinderTrace_pushOff ..).mul
  obtain ⟨_, _, _, _, d, _, _, h⟩ := a.isSurgeryTrace
  rw [← h]
  exact TracePushOff.mk _ _ (d.pushOff (RelativePushOff.attachingFaces_pushOff p))

omit [CompactSpace X] [T2Space X] in
lemma homeomorphTrace_pushOff (n : ℕ) (e : X ≃ₜ Y) :
    TracePushOff n (homeomorphTrace e) :=
  TracePushOff.mk _ _ (RelativePushOff.of_homeomorph n e)
end DifferentialTopology.Handles

end

end

end OAI
