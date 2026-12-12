module

public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Finsupp.Weight

/-! # Degree of cleared Jacobian entries -/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open MvPolynomial

variable {I R : Type*} [CommRing R]

-- Adapted rather than imported to avoid a large dependency.
public lemma degree_pderiv (p : MvPolynomial I R) (i) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  refine Finset.sup_le fun d hd => ?_
  rw [mem_support_iff, coeff_pderiv] at hd
  exact (Finsupp.degree_mono le_self_add).trans
    (le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hd)))

public lemma degree_clearedEntry (Z N : MvPolynomial I R) (j) :
    (Z * pderiv j N - N * pderiv j Z).totalDegree ≤ Z.totalDegree + N.totalDegree := by
  refine (totalDegree_sub ..).trans (max_le ?_ ?_)
  · exact (totalDegree_mul ..).trans (Nat.add_le_add_left (degree_pderiv ..) _)
  · rw [Nat.add_comm]
    exact (totalDegree_mul ..).trans (Nat.add_le_add_left (degree_pderiv ..) _)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
