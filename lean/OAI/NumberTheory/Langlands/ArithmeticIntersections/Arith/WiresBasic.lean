module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Wires
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
public import OAI.NumberTheory.Langlands.TensorPP.OfCategoryInterchange

/-! Wire cylinders are the usual tensor operations on cuts. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable (R : Arith) [R.NeutralTensor]

private theorem mul_hom (X Y : R.N) :
    ((R.nInclT.seq R.genT).mul X Y).hom = aid ((R.ofN (X ⊗ₒ Y)).gen) := by
  change aid _ ≫ₐ R.gen.map (aid (R.nIncl (X ⊗ₒ Y))) = _
  rw [Mor.aid_seq, AF.map_aid]
  rfl

theorem wires_cyl {X : R.N} (p : R.wires.pred X) (Y : R.N) :
    R.wires.ten.cyl Y p = (tRight (R.ofN Y).gen).sub p := by
  change ((R.nInclT.seq R.genT).mul X Y).hom.push _ = _
  rw [mul_hom]
  exact Mor.aid_push ((tRight (R.ofN Y).gen).sub p)

theorem wires_lcyl (X : R.N) {Y : R.N} (q : R.wires.pred Y) :
    R.wires.ten.lcyl X q = (tLeft (R.ofN X).gen).sub q := by
  refine (R.wireSys.pull_lcyl (R.nInclT.seq R.genT) X q).trans ?_
  rw [mul_hom]
  exact (Mor.aid_push _).trans (TensorPP.ofCategory_lcyl R.G _ q)

theorem wires_rect {X Y : R.N} (p : R.wires.pred X) (q : R.wires.pred Y) :
    R.wires.ten.rect p q = Sb.tensor (X := (R.ofN X).gen) (Y := (R.ofN Y).gen) p q := by
  rw [TensorPP.rect, wires_lcyl, wires_cyl]
  exact (Sb.tensor_eq_inf (X := (R.ofN X).gen) (Y := (R.ofN Y).gen) p q).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
