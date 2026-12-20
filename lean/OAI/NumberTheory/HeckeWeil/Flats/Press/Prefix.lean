module
public import OAI.NumberTheory.HeckeWeil.Flats.Deploy.Scan

/-! Unkeyed prefix packing and its local certificate. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Classical

variable {I : Type} [Fintype I] {d : ℕ}

/-- Range for offsets. -/
@[oom_inline] abbrev Span (I : Type) (d : ℕ) := Fin (Nat.card I * d + 1)

/-- Rank-order prefix offsets (exclusive prefix). Both a public circuit when on arcs, and
locally checkable by private jobs when on lanes. -/
@[wire_rule] def spool (w : I → Fin d) : I → Span I d :=
  Seg.offset (fun i => ((), w i))

namespace spool

variable (w : I → Fin d)

lemma fits (i) : (spool w i).val + (w i).val ≤ ∑ j, (w j).val := by
  simpa [spool] using Seg.offset_end (fun i => ((), w i)) i

lemma inj {i j} {k l : ℕ} (hi : k < (w i).val) (hj : l < (w j).val)
    (e : (spool w i).val + k = (spool w j).val + l) : i = j ∧ k = l :=
  Seg.offset_inj (i := i) (j := j) (fun i => ((), w i)) rfl hi hj e

/-- Rank in prefix order. -/
def rank (i : I) := ((Finite.equivFin I) i).val

/-- Predecessor (self at first). -/
def prev (i : I) : I :=
  (Finite.equivFin I).symm ⟨rank i - 1, lt_of_le_of_lt (Nat.sub_le ..) ((Finite.equivFin I) i).isLt⟩

lemma prev_rank (i : I) : rank (prev i) = rank i - 1 := by simp [rank, prev]

/-- Exclusive offset from predecessor, resetting at first (fallback on overflow). -/
def step (i : I) (last : Span I d) (wLast : Fin d) : Span I d :=
  if rank i = 0 then 0 else
    let v := last.val + wLast.val
    if h : v < Nat.card I * d + 1 then ⟨v, h⟩ else 0

lemma step_eq (i : I) :
    step i (spool w (prev i)) (w (prev i)) = spool w i := by
  unfold step
  split
  · rename_i h
    unfold rank at h
    exact Fin.ext (by simp [spool, Seg.offset, Seg.charge, h])
  · rename_i h
    have : rank (prev i) + 1 = rank i := by rw [prev_rank]; omega
    unfold rank at this
    have he := Seg.charge_step (fun i => ((), w i)) (prev i) ()
    rw [this, ite_eq_left rfl] at he
    change (spool w i).val = (spool w (prev i)).val + (w (prev i)).val at he
    simp only [← he, dite_eq_left (spool w i).isLt]

lemma unique (x : I → Span I d) (e : ∀ i, x i = step i (x (prev i)) (w (prev i))) (i) :
    x i = spool w i := by
  refine (measure rank).wf.induction (C := fun j => x j = spool w j) i ?_
  · intro i ih
    rw [e i, ← step_eq w i]
    by_cases h : rank i = 0
    · simp [step, h]
    · rw [ih (prev i) (show rank (prev i) < rank i by rw [prev_rank]; omega)]

end OAI.NumberTheory.HeckeWeil.Flats.Press.spool
