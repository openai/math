module
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Basic

/-!
# Gaussian joint moments in terms of covariances

Here just the deterministic combinatorial formula.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat

set_option autoImplicit false

variable {ι R : Type*} [Semiring R]

/-- Gaussian pairings recursion: match the first slot and iterate on the remainder. -/
def PairMom (cov : ι → ι → R) : List ι → R
  | [] => 1
  | i :: l => ∑ j : Fin l.length, cov i l[j] * PairMom cov (l.eraseIdx j)
termination_by l => l.length
decreasing_by
  simp only [List.length_cons, List.length_eraseIdx_of_lt j.isLt]
  omega

@[simp] theorem PairMom_nil (cov : ι → ι → R) : PairMom cov [] = 1 := by rw [PairMom]

theorem PairMom_cons (cov : ι → ι → R) (i : ι) (l : List ι) :
    PairMom cov (i :: l) =
      ∑ j : Fin l.length, cov i l[j] * PairMom cov (l.eraseIdx j) := by rw [PairMom]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Stat
