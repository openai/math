module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithBs
public import OAI.NumberTheory.Langlands.ArithRows
public import OAI.NumberTheory.Langlands.FullSub.LMSFullSub
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Rows on bounded-slope bundles

Regularity on all bundles; `R.bs.inclR` includes bounded-slope bundles.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands
open ArithmeticIntersections

variable {R : Arith}

instance : Rows.Regular R.B where
  subsingleton := inferInstanceAs (Subsingleton Unit)
  active h := R.rank_pos (mt (AF.Faithful.of_map_isZero R.faithful_gen) h)

namespace Row

variable [R.BsClosed]

abbrev asB (A : Row R.Bs) : Row R.B := R.bs.inclR.row A

abbrev asBs (A : Row R.B) (h : A.bdl.BoundedSlopes) : Row R.Bs := R.bs.liftRow A h

theorem boundedSlopes_asB (A : Row R.Bs) : A.asB.bdl.BoundedSlopes := A.obj.2

@[simp] theorem dim_asB (A : Row R.Bs) : A.asB.dim = A.dim := rfl
@[simp] theorem asB_asBs (A : Row R.B) (h) : (A.asBs h).asB = A := rfl
@[simp] theorem asBs_asB (A : Row R.Bs) (h) : A.asB.asBs h = A := rfl
@[simp] theorem dim_asBs (A : Row R.B) (h) : (A.asBs h).dim = A.dim := rfl

end Row
end OAI.NumberTheory.Langlands
