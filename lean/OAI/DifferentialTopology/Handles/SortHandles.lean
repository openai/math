module

public import OAI.DifferentialTopology.Handles.Batches

/-! Ordering handle attachments by index. -/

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
variable {u : Trace X Y} {v : Trace Y Z} {w : Trace X Z} {n m : ℕ}

/-- Successive handle batches of indices zero through n. -/
def OrderedBatches : ℕ → ∀ (X Y : Type) [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
    [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y], Trace X Y → Prop
  | 0, _, _, _, _, _, _, _, _, u => SurgeryBatch 0 u
  | n+1, X, Y, _, _, _, _, _, _, u => ∃ (W : CompactLevel) (v : Trace X W) (w : Trace W Y),
    OrderedBatches n _ _ v ∧ SurgeryBatch (n+1) w ∧ u = v •• w

abbrev SortedThrough (n : ℕ) (u : Trace X Y) := OrderedBatches n _ _ u

lemma sortedThrough_zero_iff :
    SortedThrough 0 u ↔ SurgeryBatch 0 u := by rw [SortedThrough, OrderedBatches]

lemma genericDisks : SortedThrough (n+1) u ↔ ∃ (W : CompactLevel) (v : Trace X W) (w : Trace W Y),
    SortedThrough n v ∧ SurgeryBatch (n+1) w ∧ u = v •• w := by simp [SortedThrough, OrderedBatches]

lemma SortedThrough.preserves_dimension (a : SortedThrough n u) (r : n ≤ 5)
    (e : HasDimension X 4) : HasDimension Y 4 := by
  induction n generalizing Y with
  | zero => exact (sortedThrough_zero_iff.mp a).preserves_dimension r e
  | succ n ih =>
    obtain ⟨_, _, _, s, t, _⟩ := genericDisks.mp a
    exact t.preserves_dimension r (ih s (by omega))

lemma SortedThrough.cylinder (n) [Nonempty X] : SortedThrough n (cylinderTrace X) := by
  induction n with
  | zero => exact sortedThrough_zero_iff.mpr (SurgeryBatch.cylinder _ _)
  | succ n ih => exact genericDisks.mpr ⟨compactLevel X, _, _, ih, SurgeryBatch.cylinder _ X, by simp⟩

lemma SortedThrough.append [Nonempty X] [Nonempty Y]
    (a : SortedThrough n u) (b : SurgeryBatch m v) (p : m ≤ n) (r : n ≤ 5) (e : HasDimension X 4) :
    SortedThrough n (u •• v) := by
  have l := a.preserves_dimension r e
  induction n generalizing Y Z with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact sortedThrough_zero_iff.mpr ((sortedThrough_zero_iff.mp a).mul b l r)
  | succ n ih =>
    obtain ⟨_, _, _, d, t, rfl⟩ := genericDisks.mp a
    apply genericDisks.mpr
    obtain rfl|q := p.eq_or_lt
    · exact ⟨_, _, _, d, t.mul b l r, trace_assoc ..⟩
    obtain ⟨_, _, _, m0, n0, i⟩ := t.exchange_order b l q r
    have p' : n ≤ 5 := by omega
    exact ⟨_, _, _, ih d m0 (by omega) p' (d.preserves_dimension p' e), n0, by
        rw [trace_assoc, i, trace_assoc]⟩

lemma SortedThrough.more [Nonempty X] [Nonempty Y] (a : SortedThrough n u)
    (b : SortedThrough m v) (p : m ≤ n) (r : n ≤ 5) (e : HasDimension X 4) :
    SortedThrough n (u •• v) := by
  induction m generalizing Z with
  | zero => exact a.append (sortedThrough_zero_iff.mp b) p r e
  | succ m ih =>
    obtain ⟨_, _, _, s, t, rfl⟩ := genericDisks.mp b
    rw [← trace_assoc]
    exact (ih s (by omega)).append t p r e

/-- A trace consisting of surgeries in order 0,...,5. -/
abbrev SortedTrace (u : Trace X Y) := SortedThrough 5 u

lemma SurgeryBatch.sorted [Nonempty X] (b : SurgeryBatch n u) (p : n ≤ 5) (e : HasDimension X 4) :
    SortedTrace u := by
  rw [← b.withCylinder_eq]
  exact (SortedThrough.cylinder 5).append b p le_rfl e

lemma SortedTrace.compose [Nonempty X] [Nonempty Y] (a : SortedTrace u) (b : SortedTrace v)
    (e : HasDimension X 4) : SortedTrace (u •• v) :=
  SortedThrough.more a b le_rfl le_rfl e

lemma SortedTrace.decompose_by_index (a : SortedTrace u) :
    ∃ (A B C D E : CompactLevel) (p : Trace X A) (q : Trace A B) (r : Trace B C)
      (s : Trace C D) (t : Trace D E) (v : Trace E Y),
      SurgeryBatch 0 p ∧ SurgeryBatch 1 q ∧ SurgeryBatch 2 r ∧ SurgeryBatch 3 s ∧ SurgeryBatch 4 t ∧ SurgeryBatch 5 v ∧
        u = p •• q •• r •• s •• t •• v := by
  obtain ⟨_, _, _, x, w5, rfl⟩ := (genericDisks (n := 4)).mp a
  obtain ⟨_, _, _, y, w4, rfl⟩ := (genericDisks (n := 3)).mp x
  obtain ⟨_, _, _, z, w3, rfl⟩ := (genericDisks (n := 2)).mp y
  obtain ⟨_, _, _, k, w2, rfl⟩ := (genericDisks (n := 1)).mp z
  obtain ⟨_, _, _, m, w1, rfl⟩ := (genericDisks (n := 0)).mp k
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, sortedThrough_zero_iff.mp m, w1, w2, w3, w4, w5, by simp only [trace_assoc]⟩

end DifferentialTopology.Handles

end

end

end OAI
