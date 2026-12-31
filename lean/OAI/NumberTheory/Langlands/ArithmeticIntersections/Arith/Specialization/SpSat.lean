module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
public import OAI.NumberTheory.Langlands.Mor.SatMono
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.SatMonoReduce
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Specialization along saturated embeddings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization


variable {R : Arith} {v : R.Place} (s : Specialization v) [s.Good]
  (a b : ℝ) (A B : R.Bundle) {f : Mor A.obj B.obj}

lemma push_sp_sat (h : f.SatMono) (X : A.Cut) :
    ((v.reduce a b).map f).push (s.sp a b A X) = s.sp a b B ((A.map B f).push X) := by
  apply eq_of_le_of_rk_ge (s.push_sp_le a b A B f le_rfl)
  change R.deg _ ≤ R.deg _
  rw [R.deg_push_of_monic (h.reduce_monic ..), deg_sp, deg_sp]
  exact mul_le_mul_of_nonneg_left ((len R.G).sb_push_le (A.map B f) X)
    (mul_nonneg v.weight_pos.le (le_max_right ..))

lemma sp_range_sat (h : f.SatMono) :
    s.sp a b B (A.map B f).range = ((v.reduce a b).map f).range := by
  simpa only [sp_top, Mor.push_top] using (s.push_sp_sat a b A B h ⊤).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
