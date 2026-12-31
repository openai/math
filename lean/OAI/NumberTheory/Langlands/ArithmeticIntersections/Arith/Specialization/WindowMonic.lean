module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic

/-! If a bundle arrow reduces to a monic, reduction commutes with specialized images. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

namespace Specialization
variable {v : R.Place} (s : Specialization v) [s.Good] (a b : ℝ)
variable {A B : R.Bundle} {f : Mor A.gen B.gen}
  {g : Mor (v.reduce a b A.obj) (v.reduce a b B.obj)}

lemma push_exact (X) (k : g.Monic)
    (h : g.push (s.sp a b A X) ≤ s.sp a b B (f.push X)) :
    g.push (s.sp a b A X) = s.sp a b B (f.push X) := by
  apply eq_of_le_of_rk_ge h
  rw [rk_sb,rk_sb,R.deg_push_of_monic k,s.deg_sp,s.deg_sp]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg v.weight_pos.le (le_max_right ..))
  exact (len R.G).sb_push_le ..

lemma push_sp_monic (A B : R.Bundle) {f : Mor A.obj B.obj}
    (k : ((v.reduce a b).map f).Monic) (X : A.Cut) :
    ((v.reduce a b).map f).push (s.sp a b A X) =
      s.sp a b B ((A.map B f).push X) :=
  s.push_exact a b X k (s.push_sp_le a b A B f le_rfl)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
