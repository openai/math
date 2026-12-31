module

public import OAI.MathematicalPhysics.NewtonianGravity.Level

/-!
# Volumes for the outcome results

Paper I §1. Besides the list in §1.1, includes the binary joint levels in the remark after
Theorem A.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.NewtonianGravity

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- Admissible volumes: all listed volumes; also laboratory binary joints and nonempty
centered binary joints of nonzero angular momentum. Assumes at least two bodies. -/
def Mass.Admissible (m : Mass ι) (l : Level d) : Prop :=
  match l with
  | .joint _ j => 3 ≤ Fintype.card ι ∨ (j ≠ 0 ∧ (m.locus l).Nonempty)
  | _ => True

theorem Level.Valid.admissible {l : Level d} (h : l.Valid (Fintype.card ι)) (m : Mass ι) :
    m.Admissible l := by
  cases l with
  | joint => exact .inl h
  | _ => trivial

theorem Mass.admissible_of_three_le (m : Mass ι) (l : Level d) (h : 3 ≤ Fintype.card ι) :
    m.Admissible l := by
  cases l with
  | joint => exact .inl h
  | _ => trivial

end OAI.MathematicalPhysics.NewtonianGravity
