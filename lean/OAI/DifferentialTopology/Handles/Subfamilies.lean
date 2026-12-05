module

public import OAI.DifferentialTopology.Handles.SmoothCancellation

/-! Restricting a family of handle attachments to a subset of its indices. -/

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

variable {I J D : Type} [Finite I] [Finite J] [Finite D]
variable {p q : ℕ} {f : UniformAttachingMaps I p q X} {g : UniformAttachingMaps I q p Y}
    {c : X → Y}

def constantIndexEquiv (J D : Type) (p) :
    ∀ i, euclidean ((constantIndex J p ✣ constantIndex D p) i) ≃ₗᵢ[ℝ] euclidean p
  | .inl _ => .refl ..
  | .inr _ => .refl ..

def select {I J : Type}
    (w : J → I) (f : UniformAttachingMaps I p q X) : UniformAttachingMaps J p q X :=
  fun j => f (w j)

def splitAtPartition (u : J ⊕ D ≃ I) (f : UniformAttachingMaps I p q X) :=
  sumAttachingMaps (select (u ∘ .inl) f) (select (u ∘ .inr) f)

omit [TopologicalSpace X] [SmoothRetract X] [CompactSpace X] [Finite I] [Finite J] [Finite D] in
lemma splitAtPartition_eq (u : J ⊕ D ≃ I) (f : UniformAttachingMaps I p q X) :
    splitAtPartition u f = reframe u (constantIndexEquiv J D p) (constantIndexEquiv J D q) f :=
  funext (Sum.rec (fun _ => rfl) (fun _ => rfl))

omit [CompactSpace X] [CompactSpace Y] in
lemma FramedSurgery.cut (u : J ⊕ D ≃ I) (b : FramedSurgery f g c) :
    FramedSurgery (splitAtPartition u f) (splitAtPartition u g) c := by
  rw [splitAtPartition_eq, splitAtPartition_eq]; apply b.reframe

lemma FramedSurgery.trace_eq_of_partition (u : J ⊕ D ≃ I) (b : FramedSurgery f g c) :
    (b.cut u).trace = b.trace := by
  have h := b.trace_reframe (e := u) (constantIndexEquiv J D p) (constantIndexEquiv J D q)
  suffices t : ∃ a : FramedSurgery (splitAtPartition u f) (splitAtPartition u g) c, a.trace = b.trace from t.choose_spec
  rw [splitAtPartition_eq, splitAtPartition_eq]
  exact ⟨_, h⟩

abbrev remainingIndices (x : I) := ({x} : Set I)ᶜ
def singleIndexFirst (x : I) : Unit ⊕ remainingIndices x ≃ I := by
  classical
  exact (Equiv.sumCongr (Equiv.Set.singleton x).symm (.refl ↥(remainingIndices x))).trans
    (Equiv.Set.sumCompl _)

def singleIndexLast (x : I) : remainingIndices x ⊕ Unit ≃ I :=
    (Equiv.sumComm ..).trans (singleIndexFirst x)

omit [Finite I] in
lemma singleIndexFirst_spec (x : I) (u : Unit) : singleIndexFirst x (.inl u) = x := by rfl

lemma card_remainingIndices (x : I) :
    Nat.card (remainingIndices x) < Nat.card I := by
  rw [← Nat.card_congr (singleIndexLast x), Nat.card_sum]; simp

def selectedAttachment (f : UniformAttachingMaps I p q X) (x : I) : UniformAttachingMaps Unit p q X := fun _ => f x

variable [Nonempty X]

lemma FramedSurgery.single (x : I) (b : FramedSurgery f g c)
    (n : 0 < q) :
    ∃ A : CompactLevel, ∃ r : UniformAttachingMaps Unit q p A, ∃ d, ∃ a : FramedSurgery (selectedAttachment f x) r d,
    ∃ t : Trace A Y, HasSurgeryPresentation (constantIndex (remainingIndices x) p) (constantIndex (remainingIndices x) q) t ∧
      b.trace.withCylinder = a.trace.withCylinder •• t := by
  obtain ⟨A, _, _, a, _, _, w, _, _, h⟩ :=
    (b.cut (singleIndexFirst x)).split_first (fun _ => n)
  exact ⟨A, _, _, a, _, w.surgeryPresentation, (congr_arg Trace.withCylinder ((b.trace_eq_of_partition (singleIndexFirst x)).symm.trans h)).trans (a.commutesWithCylinder.mul_withCylinder _)⟩

lemma FramedSurgery.split_single_attachment (x : I) (b : FramedSurgery f g c)
    (n : 0 < q) :
    ∃ A : CompactLevel, ∃ r : UniformAttachingMaps Unit q p Y, ∃ f' : UniformAttachingMaps Unit p q A,
    ∃ d, ∃ a : FramedSurgery r f' d,
    ∃ t : Trace X A, HasSurgeryPresentation (constantIndex (remainingIndices x) p) (constantIndex (remainingIndices x) q) t ∧
      b.trace.withCylinder = t •• a.trace.withCylinder.reverse := by
  obtain ⟨A, _, _, v, _, _, w, _, _, h⟩ :=
    (b.cut (singleIndexLast x)).split_first (fun _ => n)
  obtain ⟨_, a, i, _, _⟩ := w.rev
  refine ⟨A, _, _, _, a, _, v.surgeryPresentation,?_⟩
  rw [i,← w.commutesWithCylinder.reverse_withCylinder, Trace.reverse_reverse]
  exact (congr_arg Trace.withCylinder ((b.trace_eq_of_partition (singleIndexLast x)).symm.trans h)).trans (v.commutesWithCylinder.mul_withCylinder _)
end DifferentialTopology.Handles

end

end

end OAI
