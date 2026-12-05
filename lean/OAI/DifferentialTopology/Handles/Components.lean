module

public import OAI.DifferentialTopology.Handles.RemoveBatch
public import OAI.DifferentialTopology.Handles.SmoothCancellation

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y Z : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
 [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z]

def ExtendsColoring (a : X → Bool) (b : Y → Bool) (t : Trace X Y) :=
  ∃ W : CompactHausdorff, ∃ i : X → W, ∃ j : Y → W, ∃ h u v,
    ContinuousInjection.trace (i := i) (j := j) u v = t ∧
    Continuous h ∧ h ∘ i = a ∧ h ∘ j = b

variable {p : X → Bool} {q : Y → Bool} {r : Z → Bool}
    {s : Trace X Y} {t : Trace Y Z}

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
omit [SmoothRetract X] [CompactSpace X] [SmoothRetract Y] [CompactSpace Y] in
lemma ExtendsColoring.coloring_trace {i : X → W} {j : Y → W}
    {h} (m : Continuous h)
    (u : ContinuousInjection i) (v : ContinuousInjection j)
    (a : h ∘ i = p) (b : h ∘ j = q) :
    ExtendsColoring p q (u.trace v) :=
  ⟨compactHausdorff W, i, j, h, u, v, rfl, m, a, b⟩

omit [SmoothRetract X] [CompactSpace X] [SmoothRetract Y] [CompactSpace Y] in
lemma ExtendsColoring.rev (a : ExtendsColoring p q s) : ExtendsColoring q p s.reverse := by
  obtain ⟨_, _, _, _, _, _, rfl, h, rfl, rfl⟩ := a
  exact coloring_trace h _ _ rfl rfl

omit [SmoothRetract X] [CompactSpace X] [SmoothRetract Y] [CompactSpace Y] in
lemma ExtendsColoring.cont (a : ExtendsColoring p q s) : Continuous q := by
  obtain ⟨_, _, _, _, _, c, _, d, _, rfl⟩ := a
  exact d.comp c.continuous

omit [SmoothRetract Y] [SmoothRetract X] [CompactSpace X] [SmoothRetract Z] [CompactSpace Z] in
lemma ExtendsColoring.compose_colorings (a : ExtendsColoring p q s) (b : ExtendsColoring q r t) :
    ExtendsColoring p r (s •• t) ∧ (TraceExtensionProperty 1 (s •• t) → ∀ x y, q x = q y) := by
  obtain ⟨_, i, j, _, _, v, rfl, c, rfl, rfl⟩ := a
  obtain ⟨_, m, u, _, d, _, rfl, e, j', rfl⟩ := b
  obtain ⟨W, h, _, l⟩ := exists_compactPushout v d
  rw [compose_via_pushout l]
  obtain ⟨z, n, k, y⟩ := l.paste c e (congr_fun j'.symm)
  refine ⟨ExtendsColoring.coloring_trace n _ _ (funext fun x => k _) (funext fun x => y _),?_⟩
  intro b x t
  have : Nonempty W := ⟨h (j x)⟩
  rw [comp_apply, comp_apply,← k,← k]
  exact (b.extension_of_trace.isPathConnected.isConnected.isPreconnected.image _ n.continuousOn).subsingleton
    (mem_image_of_mem _ trivial) (mem_image_of_mem _ trivial)

omit [SmoothRetract Y] [SmoothRetract X] [CompactSpace X] [SmoothRetract Z] [CompactSpace Z] in
lemma ExtendsColoring.mul (a : ExtendsColoring p q s) (b : ExtendsColoring q r t) :
    ExtendsColoring p r (s •• t) := (a.compose_colorings b).1

lemma cyl_extendsColoring (h : Continuous p) :
    ExtendsColoring p p (cylinderTrace X) :=
  ExtendsColoring.coloring_trace (h.comp continuous_fst) _ _ rfl rfl

omit [SmoothRetract Y] [CompactSpace Y] in
lemma ExtendsColoring.withCylinder (a : ExtendsColoring p q s) : ExtendsColoring p q s.withCylinder :=
  (cyl_extendsColoring a.rev.cont).mul a

def ColorableTrace (p : X → Bool) (s : Trace X Y) := ∃ q, ExtendsColoring p q s
def ExtendsAllColorings (s : Trace X Y) := ∀ p, Continuous p → ColorableTrace p s

omit [SmoothRetract Y] [SmoothRetract X] [CompactSpace X] [SmoothRetract Z] [CompactSpace Z] in
lemma ColorableTrace.mul
    (a : ColorableTrace p s) (b : ExtendsAllColorings t) : ColorableTrace p (s •• t) := by
  obtain ⟨_, c⟩ := a
  obtain ⟨_, d⟩ := b _ c.cont
  exact ⟨_, c.mul d⟩

omit [SmoothRetract Y] [SmoothRetract X] [CompactSpace X] [SmoothRetract Z] [CompactSpace Z] in
lemma ExtendsAllColorings.mul
    (a : ExtendsAllColorings s) (b : ExtendsAllColorings t) : ExtendsAllColorings (s •• t) := fun _ v => (a _ v).mul b

omit [SmoothRetract X] [CompactSpace X] [SmoothRetract Y] [SmoothRetract Z] [CompactSpace Z] in
lemma TraceExtensionProperty.mono (v : TraceExtensionProperty 1 (s •• t))
    (a : ColorableTrace q s.reverse) (b : ColorableTrace q t) :
    ∀ x y, q x = q y := by
  obtain ⟨_, d⟩ := a
  obtain ⟨_, e⟩ := b
  exact ((Trace.reverse_reverse s ▸ d.rev : ExtendsColoring _ _ s).compose_colorings e).2 v

variable {I : Type} [Finite I] {k h : I → ℕ}
  {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}

-- colors at all marks determined on centers
omit [CompactSpace X] [Finite I] in
lemma coloring_eq_on_core (a : Continuous p) (w : AdmissibleAttachingMaps f)
    (z : attachingRegions k h) :
    p (attachingMap f z) = p (coreSphere f z.1 z.2.1) := by
  let t : unitEuclideanDisk (h z.1) → Bool := fun v => p (attachingMap f ⟨z.1, z.2.1, v⟩)
  have c : Continuous t := (a.comp w.continuousInjection.continuous).comp ((continuousInjection_sigma _ _).continuous.comp (by fun_prop))
  let : PreconnectedSpace (unitEuclideanDisk (h z.1)) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_closedBall _ _).isPreconnected
  exact (isPreconnected_univ.image _ c.continuousOn).subsingleton
    ⟨z.2.2, trivial, rfl⟩ ⟨0, trivial, rfl⟩

omit [CompactSpace Y] in
lemma FramedSurgery.colorableTrace (j : FramedSurgery f g c) (a : Continuous p)
    {t : I → Bool} (d : ∀ i x, p (coreSphere f i x) = t i) :
    ColorableTrace p j.trace.withCylinder := by
  obtain ⟨_, l, r, _, u, v, _, w⟩ := j.isSurgeryTrace
  obtain ⟨m, b, m₁, _⟩ := u.paste a
    (show Continuous (fun z : handleBlocks k h => t z.1) from
      continuous_sigma_iff.mpr (fun i => @continuous_const _ _ _ _ (t i)))
    (fun z => (coloring_eq_on_core a j.sourceAdmissible z).trans (d _ _))
  rw [← w]
  exact ⟨m ∘ r, (ExtendsColoring.coloring_trace b u.leftInjection v.leftInjection (funext m₁) rfl).withCylinder⟩

omit [CompactSpace Y] in
lemma SurgeryBatch.extend {n} (a : SurgeryBatch n s) (v : 2 ≤ n) : ExtendsAllColorings s := by
  obtain ⟨I, _, f, _, _, j, rfl⟩ := a
  intro p b
  have : ConnectedSpace (unitEuclideanSphere n) := connected_unitSphere (by simpa)
  let y := Classical.choice (inferInstance : Nonempty (unitEuclideanSphere n))
  refine j.colorableTrace b (t := fun i => p (coreSphere f i y)) fun i x => ?_
  have t := b.comp (continuousOn_univ.mp (j.sourceAdmissible.core_embeddingOn i).cont)
  exact (isPreconnected_univ.image _ t.continuousOn).subsingleton
    ⟨x, trivial, rfl⟩ ⟨y, trivial, rfl⟩
end DifferentialTopology.Handles

end

end

end OAI
