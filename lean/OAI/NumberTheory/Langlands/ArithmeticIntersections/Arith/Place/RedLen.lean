module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RedPP
public import OAI.NumberTheory.Langlands.SubLength

/-!
# Ordinary PP length on a window
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R) (a b : ℝ)

/-- The PP length induced by ordinary local length. Not used as an instance,
since a metric instance may instead be defined using degree (factor of weight). -/
noncomputable def redLen : (v.redPP a b).toRawPP.Length :=
  (v.red a b).subLength v.len (by
    intro _ _ _ _ _ _ h
    unfold len
    rw [R.deg_exact h, add_div])

theorem redLen_apply {A : R.B} (p : (v.redPP a b).pred A) :
    v.redLen a b p = v.len (Sb.obj p) := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
