module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Move
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
open CategoryTheory SharedCat QSlot
open scoped Cut

variable {T A : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* A] [Preadditive A] [Limits.HasCokernels A]

variable {F : T ⥤ A} {ps qs : List (Cut T)} {a b g : Cut T}

private lemma moveKill (h : Killed (QSlot F ps) a)
    (k : ∀ p ∈ ps, Killed (QSlot F qs) (p+b)) :
    Killed (QSlot F qs) (b+a) :=
  add_comm a b ▸ Move.killed ⟨b.2,k⟩ h

/-- If g kills after imposing a or after imposing b, comaximality of a,b
gives: g kills after imposing a+b. -/
lemma glue_add (hz : Killed (QSlot F (a::b::ps)) 0)
    (ha : Killed (QSlot F (a::ps)) g) (hb : Killed (QSlot F (b::ps)) g) :
    Killed (QSlot F ((a+b)::ps)) g := by
  have base (d e : Cut T) (hd : d ∈ ps) : Killed (QSlot F ((a+b)::ps)) (d+e) :=
    (killed F (List.mem_cons_of_mem _ hd)).mono le_self_add
  rw [← add_zero g]
  apply moveKill hz
  simp only [List.mem_cons, forall_eq_or_imp]
  refine ⟨moveKill hb ?_, moveKill ha ?_, fun d hd => base _ _ hd⟩
  · simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨by rw [add_comm b]; exact killed _ List.mem_cons_self, fun d hd => base _ _ hd⟩
  · simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨killed _ List.mem_cons_self, fun d hd => base _ _ hd⟩

variable {ι : Type*} {f : ι → Cut T}

/-- If g kills after imposing any one of a finite collection of
pairwise comaximal cuts, g kills after imposing their sum. -/
lemma glue_sum
    (hz : ∀ i j, i ≠ j → Killed (QSlot F (f i::f j::ps)) 0)
    (s : Finset ι)
    (h : ∀ i ∈ s, Killed (QSlot F (f i::ps)) g) :
    Killed (QSlot F ((∑ i ∈ s, f i)::ps)) g := by
  classical
  induction s using Finset.induction_on generalizing ps g with
  | empty =>
    rw [Finset.sum_empty]
    exact (killed F List.mem_cons_self).mono g.2
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    -- To employ tail induction on the comaximality condition,
    -- apply glue_add with tail first.
    rw [add_comm]
    refine glue_add ?_ (ih hz (fun j hj => h j (Finset.mem_insert_of_mem hj)))
      (h i (Finset.mem_insert_self ..))
    refine ih ?_ ?_
    · intro j k ne
      exact (hz j k ne).res (killed_of_subset _
        (List.cons_subset_cons _ (List.cons_subset_cons _ (by simp))))
    · intro j hj
      exact hz _ _ (fun e => hi (e ▸ hj))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Incidence
