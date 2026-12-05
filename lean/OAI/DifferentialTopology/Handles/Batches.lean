module

public import OAI.DifferentialTopology.Handles.IntermediateLevels

namespace OAI

@[expose] public section

/-! A uniform group of surgeries of given index (in dimension five). -/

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
variable {u : Trace X Y} {v : Trace Y Z} {w : Trace X Z} {n m : ℕ} {I J : Type} [Finite I] [Finite J]

abbrev constantIndex (I : Type) (n : ℕ) : I → ℕ := fun _ => n
abbrev complementaryIndex := fun n : ℕ => 5-n

abbrev IndexedSurgeryBatch (I) [Finite I] (n : ℕ) (u : Trace X Y) :=
  HasSurgeryPresentation (constantIndex I n) (constantIndex I (complementaryIndex n)) u

def SurgeryBatch (n : ℕ) (u : Trace X Y) : Prop :=
  ∃ (I : Type) (_ : Finite I), IndexedSurgeryBatch I n u

omit [CompactSpace Y] in
lemma SurgeryBatch.mk (b : IndexedSurgeryBatch I n u) : SurgeryBatch n u := ⟨I, inferInstance, b⟩

lemma IndexedSurgeryBatch.rev [Nonempty X] (b : IndexedSurgeryBatch I n u) (h : n ≤ 5) :
    IndexedSurgeryBatch I (complementaryIndex n) u.reverse := by
  unfold IndexedSurgeryBatch
  rw [show complementaryIndex (complementaryIndex n) = n by unfold complementaryIndex; omega]
  exact HasSurgeryPresentation.rev b

lemma SurgeryBatch.rev [Nonempty X] (b : SurgeryBatch n u) (h : n ≤ 5) :
    SurgeryBatch (complementaryIndex n) u.reverse := by
  obtain ⟨_, _, w⟩ := b
  exact SurgeryBatch.mk (w.rev h)

lemma SurgeryBatch.of_diffeomorphism {e : X ≃ₜ Y} (a : IsDiffeomorphism ⇑e) (n) :
    SurgeryBatch n (homeomorphTrace e).withCylinder :=
  SurgeryBatch.mk (I := Empty) (HasSurgeryPresentation.of_empty_family _ _ a)

lemma SurgeryBatch.cylinder (n : ℕ) (X : Type)
    [TopologicalSpace X] [SmoothRetract X] [CompactSpace X] :
    SurgeryBatch n (cylinderTrace X) := by
  simpa [Trace.withCylinder] using SurgeryBatch.of_diffeomorphism (e :=.refl X) (IsDiffeomorphism.identity X) n

lemma SurgeryBatch.commutesWithCylinder (b : SurgeryBatch n u) : CommutesWithCylinder u := by
  obtain ⟨_, _, p⟩ := b
  exact HasSurgeryPresentation.commutesWithCylinder p
omit [CompactSpace Y] in
lemma SurgeryBatch.withCylinder_eq (b : SurgeryBatch n u) : u.withCylinder = u := by
  obtain ⟨_, _, p⟩ := b
  exact HasSurgeryPresentation.withCylinder_eq p
lemma SurgeryBatch.left {e : X ≃ₜ Y} (b : SurgeryBatch n v) (a : IsDiffeomorphism ⇑e) :
    SurgeryBatch n (homeomorphTrace e •• v) := by
  obtain ⟨_, _, w⟩ := b; exact SurgeryBatch.mk (HasSurgeryPresentation.left w a)
lemma SurgeryBatch.right {e : Y ≃ₜ Z} (b : SurgeryBatch n u) (a : IsDiffeomorphism ⇑e) :
    SurgeryBatch n (u •• homeomorphTrace e) := by
  obtain ⟨_, _, w⟩ := b; exact SurgeryBatch.mk (HasSurgeryPresentation.right w a)

omit [CompactSpace Y] in
lemma SurgeryBatch.preserves_dimension (b : SurgeryBatch n u) (h : n ≤ 5)
    (e : HasDimension X 4) : HasDimension Y 4 := by
  obtain ⟨_, _, p⟩ := b
  exact p.preserves_dimension _ e (fun _ => show n+complementaryIndex n = 5 from by unfold complementaryIndex; omega)

variable [Nonempty X] [Nonempty Y]

lemma constantIndex_sum (I J : Type) (n : ℕ) :
    constantIndex I n ✣ constantIndex J n = constantIndex (I ⊕ J) n := funext (by rintro (_|_) <;> rfl)

lemma IndexedSurgeryBatch.mul (a : IndexedSurgeryBatch I n u) (b : IndexedSurgeryBatch J n v)
    (e : HasDimension Y 4) (m : n ≤ 5) :
    IndexedSurgeryBatch (I ⊕ J) n (u •• v) := by
  have p := a.combine e
    (fun _ _ => show complementaryIndex n+n ≤ 5 from by unfold complementaryIndex; omega) b
  rw [constantIndex_sum, constantIndex_sum] at p
  exact p

lemma SurgeryBatch.mul (a : SurgeryBatch n u) (b : SurgeryBatch n v) (e : HasDimension Y 4)
    (m : n ≤ 5) :
    SurgeryBatch n (u •• v) := by
  obtain ⟨_, _, p⟩ := a; obtain ⟨_, _, q⟩ := b
  exact SurgeryBatch.mk (p.mul q e m)

lemma SurgeryBatch.exchange_order (a : SurgeryBatch n u) (b : SurgeryBatch m v)
    (e : HasDimension Y 4) (p : m < n) (q : n ≤ 5) :
    ∃ (W : CompactLevel) (r : Trace X W) (s : Trace W Z), SurgeryBatch m r ∧ SurgeryBatch n s ∧ u •• v = r •• s := by
  obtain ⟨_, _, a⟩ := a
  obtain ⟨_, _, b⟩ := b
  obtain ⟨_, _, _, w, d, t⟩ := a.exchange_order e
    (fun _ _ => show complementaryIndex n + m ≤ 5 from by unfold complementaryIndex; omega)
    (fun _ => show 0 < complementaryIndex m from by unfold complementaryIndex; omega) b
  exact ⟨_, _, _, SurgeryBatch.mk w, SurgeryBatch.mk d, t⟩

end DifferentialTopology.Handles

end

end

end OAI
