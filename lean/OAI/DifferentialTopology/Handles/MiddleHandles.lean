module

public import OAI.DifferentialTopology.Handles.PrescribeAttachingCircle
public import OAI.DifferentialTopology.Handles.SortHandles

/-! Eliminating one-handles. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X A L M N : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace A] [SmoothRetract A] [CompactSpace A]
 [TopologicalSpace L] [SmoothRetract L] [CompactSpace L]
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace N] [SmoothRetract N] [CompactSpace N]

def MiddleHandleDecomposition (p : Trace X A) :=
  ∃ (M : CompactLevel) (l : Trace X M) (u : Trace M A), SurgeryBatch 2 l ∧ SurgeryBatch 3 u ∧ p = l •• u

variable {r : UniformAttachingMaps Unit 4 1 L} {f : UniformAttachingMaps Unit 1 4 A} {d}
    {b : Trace L M} {u : Trace M N}
variable [Nonempty L] [Nonempty M]

lemma cancel_leading_one_handle [Nonempty A]
    (x : HasDimension L 4) (m₁ : SphereExtensionProperty M 1) (m₂ : SphereExtensionProperty M 2)
    (c : IsConnected (univ : Set A)) (y : HasDimension A 4)
    (a : FramedSurgery r f d)
    (p : SurgeryBatch 2 b)
    (q : SurgeryBatch 3 u) :
    MiddleHandleDecomposition (a.trace.withCylinder.reverse •• b •• u) := by
  obtain ⟨_, n, e, v⟩ := a.swap
  obtain ⟨l, k, h⟩ := a.sourceAdmissible.exists_embedded_crossing_loop (n.keep_paths y c (by decide)) x
  obtain ⟨E, W, f, _, _, i, w, _, u, z, t, g⟩ := prescribe_attaching_loop k x m₁ m₂ p
  obtain ⟨_, _, s⟩ := CrossesBeltOnce.cancelingPair (g ▸ h)
  exact ⟨W, _, _, (s.cancels (by decide) a i).absorb_into_batch u, z.mul q (p.preserves_dimension (by decide) x) (by decide),
    by rw [t]; simp only [trace_assoc]⟩

-- Short notation for complete middle connectivity.
def LowDegreeExtension {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] (p : Trace X Y) :=
  ∀ n, n ∈ Icc 1 2 → TraceExtensionProperty n p

variable [Nonempty X] {a : Trace X L}

omit [Nonempty M] [SmoothRetract N] [CompactSpace N] in
lemma extract_middle_level {t : ℕ} {z : Trace M N}
    (r : SurgeryBatch 1 a)
    (b' : SurgeryBatch 2 b)
    (q : TracePushOff t z)
    (m : t < 3)
    (h : TraceExtensionProperty t ((a •• b) •• z)) :
    SphereExtensionProperty M t := h.extension_on_level
      (by
        rw [reverse_mul]
        exact ((b'.rev (by decide)).pushOff_of_index_lt m).mul
          ((r.rev (by decide)).pushOff_of_index_lt (show t < 4 from by omega)))
      q

lemma remove_one_handles
    {L M : Type} [TopologicalSpace L] [SmoothRetract L] [CompactSpace L] [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] [Nonempty L] [Nonempty M]
    {I : Type} [Finite I]
    (c : SphereExtensionProperty X 1) (d : HasDimension X 4)
    {a : Trace X L} {b : Trace L M} {u : Trace M N}
    (r : IndexedSurgeryBatch I 1 a) (p : SurgeryBatch 2 b) (s : SurgeryBatch 3 u)
    {z : Trace N A} (v : ∀ n, n ∈ Icc 1 2 → TracePushOff n z)
    (h : LowDegreeExtension ((a •• b •• u) •• z)) :
    MiddleHandleDecomposition (a •• b •• u) := by
  cases isEmpty_or_nonempty I
  · exact ⟨compactLevel M, _, _, r.absorb_diffeomorphism p, s, trace_assoc .. |>.symm⟩
  have y : HasDimension L 4 := (SurgeryBatch.mk r).preserves_dimension (by decide) d
  have n k (m : k ∈ Icc 1 2) : SphereExtensionProperty M k := by
    have w := Nat.lt_add_one_of_le m.2
    exact extract_middle_level (SurgeryBatch.mk r) p ((s.pushOff_of_index_lt w).mul (v _ m)) w
      (by simpa only [trace_assoc] using h k m)
  obtain ⟨_, _, _, e, rfl⟩ := r
  let i := Classical.choice (show Nonempty I from ‹Nonempty I›)
  obtain ⟨W, r, f, _, j, a, b', u'⟩ := e.split_single_attachment i (by decide)
  have d' : SurgeryBatch 1 a := SurgeryBatch.mk b'
  obtain ⟨R, m, o, r', s', t⟩ := cancel_leading_one_handle y (n 1 (by decide)) (n 2 (by decide))
    (d'.preserves_connectedness d c.isPathConnected.isConnected (by decide))
    (d'.preserves_dimension (by decide) d) j p s
  rw [u', trace_assoc _ j.trace.withCylinder.reverse, t] at h ⊢
  exact remove_one_handles c d b' r' s' v h
termination_by Nat.card I
decreasing_by exact card_remainingIndices i
end DifferentialTopology.Handles

end
end
end OAI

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

variable {p : Trace X Y}

lemma LowDegreeExtension.rev (h : LowDegreeExtension p) : LowDegreeExtension p.reverse :=
  fun _ m => (h _ m).rev

variable [Nonempty X] [Nonempty Y]
omit [Nonempty Y] in
lemma MiddleHandleDecomposition.rev (h : MiddleHandleDecomposition p) :
    MiddleHandleDecomposition p.reverse := by
  obtain ⟨_, _, _, x, y, rfl⟩ := h
  exact ⟨_, _, _, y.rev (by decide), x.rev (by decide), reverse_mul ..⟩

lemma middle_decomposition_of_four_batches {A B C : CompactLevel}
    {a : Trace X A} {b : Trace A B} {c : Trace B C} {d : Trace C Y}
    (r : SurgeryBatch 1 a) (s : SurgeryBatch 2 b) (u : SurgeryBatch 3 c) (v : SurgeryBatch 4 d)
    (L : SphereExtensionProperty X 1)
    (R : SphereExtensionProperty Y 1)
    (x : HasDimension X 4) (y : HasDimension Y 4)
    (h : LowDegreeExtension ((a •• b •• c) •• d)) :
    MiddleHandleDecomposition ((a •• b •• c) •• d) := by
  obtain ⟨_, _, i⟩ := r
  obtain ⟨M, p, q, e, f, t⟩ := remove_one_handles L x i s u
    (fun n m => v.pushOff_of_index_lt (Nat.lt_add_one_of_le (m.2.trans (by decide : 2 ≤ 3)))) h
  rw [t] at h ⊢
  have j : SurgeryBatch 1 d.reverse := v.rev (by decide)
  have k := h.rev
  rw [reverse_mul, reverse_mul] at k
  obtain ⟨_, _, m⟩ := j
  simpa using (remove_one_handles R y m (f.rev (by decide)) (e.rev (by decide))
    (fun n _ => homeomorphTrace_pushOff n (.refl X)) (by simpa)).rev

lemma SortedTrace.middle_handle_decomposition
    (v : SortedTrace p)
    (x : HasDimension X 4)
    (L : SphereExtensionProperty X 1)
    (R : SphereExtensionProperty Y 1)
    (h : LowDegreeExtension p) : MiddleHandleDecomposition p := by
  have y := (show SortedThrough 5 p from v).preserves_dimension le_rfl x
  obtain ⟨A, B, C, D, E, a, b, c, d, e, f, j, s, t, u, w, z, rfl⟩ := v.decompose_by_index
  have i := h 1 (by decide)
  have g := remove_zero_handles j s
    ((t.extend le_rfl).mul ((u.extend (by decide)).mul ((w.extend (by decide)).mul (z.extend (by decide)))))
    i
  have l := i.rev
  simp only [reverse_mul, trace_assoc] at l
  have q : ExtendsAllColorings (d.reverse •• c.reverse •• b.reverse •• a.reverse) :=
    ((u.rev (by decide)).extend (by decide)).mul
      (((t.rev (by decide)).extend (by decide)).mul
        (((s.rev (by decide)).extend (by decide)).mul
          ((j.rev (by decide)).extend (by decide))))
  have vd : SurgeryBatch 4 (e •• f) := by
    have j : SurgeryBatch 0 f.reverse := z.rev (by decide)
    simpa using (remove_zero_handles j (w.rev (by decide)) q l).rev (by decide)
  have k := middle_decomposition_of_four_batches (A := B) (B := C) (C := D) g t u vd L R x y
    (by simpa [trace_assoc] using h)
  simpa [trace_assoc] using k

omit [Nonempty Y] in
/-- A dimension-five handle presentation with just 2- and 3-handles,
specified out of the middle. -/
lemma MiddleHandleDecomposition.exists_middle_pair
    (a : MiddleHandleDecomposition p)
    (x : HasDimension X 4)
    (h : LowDegreeExtension p) :
    ∃ (M : CompactLevel), HasDimension M 4 ∧ SphereExtensionProperty M 1 ∧ SphereExtensionProperty M 2 ∧
      ∃ (I J : Type) (_ : Finite I) (_ : Finite J)
      (l : UniformAttachingMaps I 3 2 M) (r : UniformAttachingMaps J 3 2 M),
      ∃ f g, ∃ t : M → X, ∃ u : M → Y,
      ∃ c : FramedSurgery l f t, ∃ d : FramedSurgery r g u, p = c.trace.withCylinder.reverse •• d.trace.withCylinder := by
  obtain ⟨M, l, r, L, R, rfl⟩ := a
  have y := L.preserves_dimension (by decide) x
  have q := L.rev (by decide)
  have e := (h 1 (by decide)).extension_on_level (q.pushOff_of_index_lt (by decide)) (R.pushOff_of_index_lt (by decide))
  have g := (h 2 (by decide)).extension_on_level (q.pushOff_of_index_lt (by decide)) (R.pushOff_of_index_lt (by decide))
  refine ⟨M, y, e, g,?_⟩
  obtain ⟨I, s, _, _, _, c, t⟩ := q
  obtain ⟨J, t', _, _, _, d, rfl⟩ := R
  exact ⟨I, J, s, t', _, _, _, _, _, _, c, d, by rw [← t, l.reverse_reverse]⟩
end DifferentialTopology.Handles

end

end

end OAI
