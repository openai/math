module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.Eval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MPSmall

/-!
# Disjoint profiles of scalar caps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Motif.Counter

open Analysis.Langlands

open ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

lemma caps_split {L : Type} {M : Motif G L} (h : M.Fits) :
    Pairwise (fun i j => Disjoint (M.lane i).cap.toProfile (M.lane j).cap.toProfile) := by
  intro i j d
  rw [disjoint_iff, ← Age.toProfile_inf (h.lanes i).compact (h.lanes j).compact,
    h.disjoint d, Age.toProfile_zero]
  rfl

variable {ι : Type} {f : ι → Profile G}

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

lemma roster_sum (h : Pairwise (fun i j => Disjoint (f i) (f j))) (s : Finset ι) :
    ∑ i ∈ s, f i = s.sup f := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sup_empty]; rfl
  | @insert i s hi ih =>
    have d : Disjoint (f i) (s.sup f) := by
      rw [Finset.disjoint_sup_right]
      exact fun j hj => h (ne_of_mem_of_not_mem hj hi).symm
    have z : f i ⊓ s.sup f = 0 := disjoint_iff.mp d
    rw [Finset.sum_insert hi, Finset.sup_insert, ih, ← Profile.sup_add_inf, z, add_zero]

lemma roster_collect {J : Type} (k : J) (p : MP G J → Prop) (zero : p 0)
    (join : ∀ {X Y}, p X → p Y → p (X ⊔ Y))
    (h : Pairwise (fun i j => Disjoint (f i) (f j))) [Fintype ι]
    (each : ∀ i, p (.single k (f i))) :
    p (.single k (∑ i, f i)) := by
  classical
  rw [roster_sum h]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    change p (.single k 0)
    simpa using zero
  | @insert i s hi ih =>
    rw [Finset.sup_insert, MP.single_sup]
    exact join (each i) ih

end OAI.NumberTheory.Langlands.BlochKato.Motif.Counter
