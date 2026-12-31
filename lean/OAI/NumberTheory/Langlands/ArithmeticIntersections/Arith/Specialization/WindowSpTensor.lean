module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowLattice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowRectangle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCylinder
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowMonic

/-! Window cylinders and specialization. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open scoped Ac

variable {R : Arith} {v : R.Place} (s : Specialization v) [s.Good]
variable (a b : ℝ) (A B : R.Bundle)

lemma sp_rgt (Y) :
    s.sp a b (A.tensor B) (.tensor ⊤ Y) =
      v.rgt a b A B (s.sp a b B Y) :=
  s.sp_top_tensor a b A B Y

lemma sp_lft (X) :
    s.sp a b (A.tensor B) (.tensor X ⊤) =
      v.lft a b A B (s.sp a b A X) := by
  have m := ((v.reduce a b).iso (tBraid B.obj A.obj)).hom_monic
  have h := s.push_sp_monic a b (B.tensor A) (A.tensor B)
    (f := (tBraid B.obj A.obj).hom) m (.tensor ⊤ X)
  rwa [sp_rgt,v.braid_rgt,Bundle.map_tBraid_hom,Sb.braid_push_tensor, eq_comm] at h

lemma sp_tensor (X : A.Cut) (Y : B.Cut) :
    s.sp a b (A.tensor B) (.tensor X Y) =
      v.lft a b A B (s.sp a b A X) ⊓ v.rgt a b A B (s.sp a b B Y) := by
  rw [sp_rect,sp_lft,sp_rgt]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
