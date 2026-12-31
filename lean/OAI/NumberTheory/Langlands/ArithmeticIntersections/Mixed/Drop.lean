module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DropBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-!
# Reading quotient cuts, including saturation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith
open scoped Ac

lemma drop_above {R : Arith} {A : R.Bundle} {U V : A.Cut}
    (h : A.Rational U) (hl : U ≤ V)
    (r : (A.drop U).Rational ((A.dropGen U).push V)) :
    (A.dropGen U).pull ((A.dropGen U).push V) = V ∧
    A.Rational V ∧
    A.sat U ≤ A.sat V ∧
    (A.dropProj U).push (A.sat V) = (A.drop U).sat ((A.dropGen U).push V) := by
  have hv : (A.dropGen U).pull ((A.dropGen U).push V) = V := by
    rw [Mor.pull_push, h.ker_dropGen, sup_eq_left.mpr hl]
  have rv : A.Rational V := hv ▸ r.pull A (A.dropProj U)
  refine ⟨hv, rv, (h.sat_le_sat rv).mpr hl, ?_⟩
  nth_rw 1 [← hv]
  rw [r.sat_pull, (A.dropProj_epic U).push_pull]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
