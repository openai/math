module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Drop
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-!
# Basics of dropping
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open scoped Ac

variable {R : Arith} (A : R.Bundle) (U : A.Cut)

theorem dropProj_epic : (A.dropProj U).Epic := Sb.proj_epic _

theorem dropGen_epic : (A.dropGen U).Epic :=
  A.epic_map (A.drop U) (A.dropProj_epic U)

variable {A U}

theorem Rational.ker_dropGen (h : A.Rational U) : (A.dropGen U).ker = U :=
  calc
    _ = A.fiber (A.dropProj U).ker := (A.fiber_ker (A.drop U) (A.dropProj U)).symm
    _ = _ := (congrArg A.fiber (Sb.ker_proj _)).trans h.fiber_sat

theorem Neutral.drop (h : A.Neutral) (g : A.Clear U) : (A.drop U).Neutral := by
  have r : A.Rational U := d_ne_bot.mp (fun e => EReal.zero_ne_bot (g.symm.trans e))
  exact neutral_iff.mpr (h.obj.quot _ (EReal.coe_eq_zero.mp (r.d_eq.symm.trans g)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
