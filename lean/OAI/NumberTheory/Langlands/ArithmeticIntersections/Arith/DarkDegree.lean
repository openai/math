module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DarkOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RkLength
import OAI.NumberTheory.Langlands.SatTensor
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Degree of a darkened object
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {u : R.UnitForm} {X : R.C} [IsBundle X]

namespace Form

theorem eclipse_iso (hu : u ≤ 0) (S : Sb X) :
    Nonempty (IsoA (u.eclipse S).obj (u.rep.obj ⊗ₒ S.obj)) := by
  have ht : u ≤ R.unit.form := hu
  have h := (monic_tensor (R.unit.fromForm_monic ht) S.incl_monic).seq (tLUnit _).hom_monic
  refine ⟨(Sb.incl_monic _).iso h ?_⟩
  rw [Sb.range_incl, Mor.range_seq, Mor.range_tensor, Bundle.range_fromForm, Sb.range_incl]
  rfl

theorem rk_eclipse (hu : u ≤ 0) (S : Sb X) : R.rk (u.eclipse S).obj = R.rk S.obj := by
  obtain ⟨i⟩ := eclipse_iso hu S
  have : R.rk u.rep.obj = 1 := u.rep.rank_eq_rk.symm.trans R.rank_unit
  rw [R.rk_iso i, R.rk_tensor, this, one_mul]

theorem deg_eclipse (hu : u ≤ 0) (S : Sb X) :
    R.deg (u.eclipse S).obj = R.deg S.obj + u.deg * R.rk S.obj := by
  obtain ⟨i⟩ := eclipse_iso hu S
  have : R.rk u.rep.obj = 1 := u.rep.rank_eq_rk.symm.trans R.rank_unit
  rw [R.deg_iso i, R.deg_tensor, this, one_mul]
  rfl

end Form

namespace Bundle

variable (A : R.Bundle)

theorem rk_dark (hu : u ≤ 0) : R.rk (A.dark u).obj = R.rk A.obj := by
  rw [← A.eclipse_top hu, Form.rk_eclipse hu, Arith.rk_top]

theorem deg_dark (hu : u ≤ 0) :
    R.deg (A.dark u).obj = R.deg A.obj + u.deg * R.rk A.obj := by
  rw [← A.eclipse_top hu, Form.deg_eclipse hu, Arith.rk_top, Arith.deg_top]

end Bundle
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
