module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR.Pane

/-!
Finite disjoint pole families.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR

variable {P : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
variable {ι : Type*} {x : ι → P}

structure Loose (x : ι → P) : Prop where
  nn (i) : 0 ≤ x i
  disj : Pairwise (fun i j => Apart (x i) (x j))

theorem apart_sum {p : P} (hp : 0 ≤ p) (s : Finset ι)
    (d : ∀ i ∈ s, Apart p (x i)) : Apart p (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (apart_zero hp).symm
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (d i (Finset.mem_insert_self ..)).add (ih (fun _ hj => d _ (Finset.mem_insert_of_mem hj)))

theorem Loose.sum (h : Loose x) {s : Finset ι} {i} (hi : i ∉ s) :
    Apart (x i) (∑ j ∈ s, x j) :=
  apart_sum (h.nn _) s fun _ hj => h.disj (ne_of_mem_of_not_mem hj hi).symm

theorem Loose.ind (h : Loose x) [Fintype ι] {H : P → Prop}
    (zero : H 0) (each : ∀ i, H (x i))
    (plus : ∀ a b, Apart a b → H a → H b → H (a+b)) :
    H (∑ i, x i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact plus _ _ (h.sum hi) (each _) ih

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RR
