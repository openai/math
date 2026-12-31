module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedLen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
# Evaluated PP length on a window
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R)

theorem isLocal_red (a b : ℝ) (A : R.B) : v.IsLocal (v.red a b A) :=
  v.isLocal_reduce a b _

theorem isLocal_red_obj {a b : ℝ} {A : R.B} (p : (v.redPP a b).pred A) :
    v.IsLocal (Sb.obj p) :=
  (v.isLocal_red a b A).of_monic (Sb.incl_monic p)

namespace Eval

variable {v} (e : v.Eval) (a b : ℝ)

/-- The PP length induced by an evaluation. -/
noncomputable def redLen : (v.redPP a b).toRawPP.Length :=
  (v.red a b).subLength e.len (fun p _ _ _ _ h => e.len_exact (v.isLocal_red_obj p) h)

theorem redLen_apply {A : R.B} (p : (v.redPP a b).pred A) :
    e.redLen a b p = e.len (Sb.obj p) := rfl

end Eval
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
