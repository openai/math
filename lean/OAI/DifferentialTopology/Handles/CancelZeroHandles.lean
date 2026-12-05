module

public import OAI.DifferentialTopology.Handles.Subfamilies
public import OAI.DifferentialTopology.Handles.Components

namespace OAI

@[expose] public section

/-! Removing zero-handles via geometric cancellation with one-handles. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {M X Y Z W : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
 [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z]
 [TopologicalSpace W] [SmoothRetract W] [CompactSpace W]

variable [Nonempty M] [Nonempty X] [Nonempty Y]
variable {f : UniformAttachingMaps Unit 5 0 M} {g : UniformAttachingMaps Unit 0 5 X}
    {c : M → X}

variable (a : FramedSurgery f g c)

lemma isEmpty_sphere_zero : IsEmpty (unitEuclideanSphere 0) :=
  ⟨fun x => by
    have h := x.unit
    rw [show x.val = 0 from Subsingleton.elim _ _, norm_zero] at h
    exact zero_ne_one h⟩

include a

omit [CompactSpace M] [CompactSpace X] [Nonempty M] [Nonempty X] in
lemma FramedSurgery.diffeoOn_coreSphere :
    DiffeoOn (coreSphere f ()) univ :=
  (a.sourceAdmissible.core_embeddingOn ()).diffeoOn_of_dim_eq fun z _ => by
    simpa [euclidean_rank, constantIndex] using (a.sourceAdmissible.thickening () z).same

omit [CompactSpace M] [CompactSpace X] [Nonempty M] in
lemma FramedSurgery.separates_new_component :
    ∃ u : M → Bool,
      Continuous u ∧
      (∃ x y, u x ≠ u y) ∧
      (∀ z, u z = true ↔ z ∈ range (coreSphere f ())) := by
  let S := range (coreSphere f ())
  classical
  have i : IsClopen S :=
    And.symm ⟨by simpa [S] using a.diffeoOn_coreSphere.image isOpen_univ,
      isCompact_range (continuousOn_univ.mp a.diffeoOn_coreSphere.cont) |>.isClosed⟩
  refine ⟨(fun z => if z ∈ S then true else false),
    continuous_if (p := (· ∈ S))
      (by simp [i.frontier_eq]) continuousOn_const continuousOn_const,?_, by simp [S]⟩
  have y := a.targetAdmissible.inhabited (fun _ => show 0<(5 : ℕ) from by decide)
  obtain ⟨r, l⟩ := Set.Nonempty.mono a.bij.surjOn y
  obtain ⟨t, t', _⟩ := l
  refine ⟨coreSphere f () (pole 4), t,?_⟩
  have u : t ∉ S := by rintro ⟨v, rfl⟩; exact t' (mem_coreImages ..)
  simp only [ite_eq_left (show coreSphere f () (pole 4) ∈ S from mem_range_self _), ite_eq_right u]
  decide

variable {I : Type} [Finite I] {e : UniformAttachingMaps I 1 4 M}
    {l : UniformAttachingMaps I 4 1 Y} {v : M → Y}
variable {s : Trace Z M} {t : Trace Y W}

omit [Nonempty Y] [CompactSpace X] [Nonempty M] [SmoothRetract Z] [CompactSpace Z] [SmoothRetract W]
    [CompactSpace W] in
lemma FramedSurgery.cancel_with_one_handle (b : FramedSurgery e l v)
    (h : TraceExtensionProperty 1 (s •• b.trace.withCylinder •• t))
    (i : ExtendsAllColorings s.reverse)
    (j : ExtendsAllColorings t) :
    ∃ (r : I) (x : unitEuclideanSphere 5) (y : unitEuclideanSphere 1),
      GeometricCancellation f (selectedAttachment e r) (.refl M) (fun _ => x) (fun _ => y) := by
  obtain ⟨p, c, ⟨x, y, n⟩, h'⟩ := a.separates_new_component
  have k : ∃ (r : I) (t : unitEuclideanSphere 1),
      p (coreSphere e r t) ≠ p (coreSphere e r positivePole) := by
    by_contra! m
    exact n (h.mono (i p c) ((b.colorableTrace c m).mul j) _ _)
  obtain ⟨r, d, m⟩ := k
  obtain rfl|rfl := mem_two_poles d
  · exact (m rfl).elim
  have w : Injective (p ∘ coreSphere e r) := by
    intro x y v; rcases mem_two_poles x with rfl|rfl <;> rcases mem_two_poles y with rfl|rfl
    exacts [rfl, (m v.symm).elim, (m v).elim, rfl]
  obtain ⟨z, z'⟩ : ∃ z, p (coreSphere e r z) = true := by
    cases d : p (coreSphere e r positivePole)
    · exact ⟨negativePole, Bool.eq_true_of_not_eq_false (d ▸ m)⟩
    · exact ⟨_, d⟩
  obtain ⟨t, v⟩ := (h' _).mp z'
  refine ⟨r, t, z, (show GeometricCancellation (p := 0) (q := 4) .. from
    ⟨fun _ => ?_, fun _ => EventuallyEq.rfl, fun i j y x h => ?_⟩)⟩
  · refine ⟨v, a.sourceAdmissible.core_smoothAt () _, b.sourceAdmissible.core_smoothAt r _, fun y l => ?_⟩
    obtain ⟨u, h⟩ := (a.diffeoOn_coreSphere.localDiffeoAt t trivial).surjectiveDifferential y l
    exact ⟨u, 0, h.symm ▸ sub_eq_self.mpr (map_zero _)⟩
  · have p : x = z := w ((h' _).mpr ⟨y, h⟩ |>.trans z'.symm)
    subst x
    exact ⟨Subsingleton.elim _ _, a.diffeoOn_coreSphere.injOn trivial trivial (h.trans v.symm), rfl⟩

omit a
variable {u : Trace X M} {k : ℕ}

omit [SmoothRetract M] [Nonempty M] [Nonempty X] [Nonempty Y] in
lemma CompositeIsDiffeomorphism.absorb_into_batch {s : Trace M Z} {t : Trace Z Y}
    (h : CompositeIsDiffeomorphism u s)
    (r : SurgeryBatch k t) :
    SurgeryBatch k (u •• s •• t) := by
  obtain ⟨e, p, q⟩ := h
  rw [← trace_assoc, q, Trace.withCylinder, cylinderTrace_homeomorphTrace, trace_assoc,
    show cylinderTrace Z •• t = t from r.withCylinder_eq]
  exact r.left p

include a
omit [Nonempty Y] [SmoothRetract Z] [CompactSpace Z] [SmoothRetract W] [CompactSpace W] in
lemma FramedSurgery.cancel_zero_and_one
    {r : Trace Z X} {p : Trace M Y}
    (b : SurgeryBatch 1 p)
    (h : TraceExtensionProperty 1 ((r •• a.trace.withCylinder.reverse) •• p •• t))
    (i : ExtendsAllColorings r.reverse)
    (j : ExtendsAllColorings t) :
    SurgeryBatch 1 (a.trace.withCylinder.reverse •• p) := by
  obtain ⟨_, _, _, _, _, w, rfl⟩ := b
  obtain ⟨y, x, z, k⟩ := a.cancel_with_one_handle w h
    (by
      simp only [reverse_mul, Trace.reverse_reverse]
      exact ((show SurgeryBatch 5 a.trace.withCylinder from SurgeryBatch.mk a.surgeryPresentation).extend (by decide)).mul i) j
  obtain ⟨_, _, _, v, q, m, l⟩ := w.single y (by decide)
  rw [l]
  exact (k.cancels (by decide) a v).absorb_into_batch (SurgeryBatch.mk m)

omit a
omit [Nonempty X] [Nonempty Y] in
lemma IndexedSurgeryBatch.of_empty_family {u : Trace X Y} [IsEmpty I]
    (r : IndexedSurgeryBatch I k u) :
    ∃ e : X ≃ₜ Y, IsDiffeomorphism ⇑e ∧ u=(homeomorphTrace e).withCylinder := by
  obtain ⟨_, _, _, m, rfl⟩ := r
  obtain ⟨e, rfl, p, i⟩ := m.homeomorph_of_empty_index
  exact ⟨_, p, congr_arg Trace.withCylinder i⟩

omit [Nonempty Y] [Nonempty M] [Nonempty X] in
lemma IndexedSurgeryBatch.absorb_diffeomorphism
    {u : Trace X M} {v : Trace M Y} {r : ℕ} [IsEmpty I]
    (a : IndexedSurgeryBatch I k u) (b : SurgeryBatch r v) :
    SurgeryBatch r (u •• v) := by
  obtain ⟨_, p, rfl⟩ := a.of_empty_family
  rw [Trace.withCylinder, cylinderTrace_homeomorphTrace, trace_assoc, show cylinderTrace _ •• v = v from b.withCylinder_eq]
  exact b.left p

omit [Nonempty Y] [SmoothRetract W] [CompactSpace W] in
lemma IndexedSurgeryBatch.remove_zero_handles {I : Type} [Finite I] {M : Type}
    [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] [Nonempty M]
    {u : Trace X M} {v : Trace M Y}
    (a : IndexedSurgeryBatch I 0 u)
    (b : SurgeryBatch 1 v)
    (r : ExtendsAllColorings t)
    (h : TraceExtensionProperty 1 (u •• v •• t)) :
    SurgeryBatch 1 (u •• v) := by
  cases isEmpty_or_nonempty I
  · exact a.absorb_diffeomorphism b
  obtain ⟨_, _, _, z, rfl⟩ := a
  let i : I := Classical.choice (by assumption)
  obtain ⟨A, f, g, c, d, w, m, w'⟩ := z.split_single_attachment i (by decide)
  rw [w'] at h
  rw [w', trace_assoc]
  have m' : IndexedSurgeryBatch _ _ _ := m
  exact IndexedSurgeryBatch.remove_zero_handles m' (d.cancel_zero_and_one b h
    (((SurgeryBatch.mk m').rev (by decide)).extend (by decide)) r)
    r (by simpa only [trace_assoc] using h)
termination_by Nat.card I
decreasing_by exact card_remainingIndices i

omit [Nonempty Y] [SmoothRetract W] [CompactSpace W] in
lemma remove_zero_handles
    {u : Trace X M} {v : Trace M Y}
    (a : SurgeryBatch 0 u) (b : SurgeryBatch 1 v) (r : ExtendsAllColorings t)
    (h : TraceExtensionProperty 1 (u •• v •• t)) :
    SurgeryBatch 1 (u •• v) :=
  let ⟨_, _, m⟩ := a
  m.remove_zero_handles b r h

end DifferentialTopology.Handles

end

end

end OAI
