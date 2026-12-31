module

public import OAI.NumberTheory.Langlands.TFun.FunFlags
public import OAI.NumberTheory.Langlands.ArithRows
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm

/-!
# The generic LMS of an arithmetic ambient

Points are L² flags on generic subobjects. LMS ranks and distances use
probability units; `toScore` uses total units.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands
open ArithmeticIntersections

variable (R : Arith)

namespace ArithmeticIntersections.Arith

theorem gen_len_row (A : Row R.B) : len R.G (R.genT.obj A.obj) = A.dim := rfl

variable [LengthComplete R.G]

/-- Generic local metric system on positive-rank bundles. -/
def generic : LMS R.B := R.genT.flags R.gen_len_row

instance : R.generic.Cone := inferInstanceAs (R.genT.flags R.gen_len_row).Cone

instance : R.generic.Pure := inferInstanceAs (R.genT.flags R.gen_len_row).Pure

end ArithmeticIntersections.Arith

namespace Row

variable {R} [LengthComplete R.G]

def toScore (A : Row R.B) : R.generic A ≃o Score2 A.bdl.Cut :=
  R.genT.toFlag R.gen_len_row A

def ofScore (A : Row R.B) : Score2 A.bdl.Cut ≃o R.generic A := A.toScore.symm

variable {A B : Row R.B}

@[simp] theorem toScore_ofScore (x : Score2 A.bdl.Cut) : A.toScore (A.ofScore x) = x := rfl

@[simp] theorem ofScore_toScore (x : R.generic A) : A.ofScore (A.toScore x) = x := rfl

@[simp] theorem toScore_zero (A : Row R.B) : A.toScore 0 = 0 := rfl

@[simp] theorem ofScore_zero (A : Row R.B) : A.ofScore 0 = 0 := rfl

theorem toScore_shift (x : R.generic A) (t : ℝ) :
    A.toScore (shift x t) = (A.toScore x).addConst t := rfl

theorem toScore_act (e : A.Iso B) (x : R.generic A) :
    (B.toScore (R.generic.act e x)).toScore = e.bdlGen.score (A.toScore x).toScore := rfl

theorem toScore_sum (h : A.Same B) (x : R.generic A) (y : R.generic B) :
    h.sum.toScore (R.generic.sum h x y) = (A.toScore x).prod (B.toScore y) := by
  apply Score2.toScore_injective
  change (R.gen.bipIso A.obj B.obj).symm.score
    ((A.toScore x).toScore.prod (B.toScore y).toScore) = _
  rw [R.gen_bipIso]
  exact IsoA.refl_score _

theorem toScore_mul (x : R.generic A) (y : R.generic B) :
    (A * B).toScore (R.generic.mul x y) = (A.toScore x).tensor (B.toScore y) :=
  Score2.toScore_injective (IsoA.refl_score ((A.toScore x).toScore.tensor (B.toScore y).toScore))

theorem toScore_interp (x y : R.generic A) (t : ℝ) :
    A.toScore (interp x y t) = interp (A.toScore x) (A.toScore y) t :=
  R.genT.toFlag_interp R.gen_len_row x y t

theorem toScore_dilate (x : R.generic A) (t : ℝ) :
    A.toScore (dilate t x) = dilate t (A.toScore x) :=
  R.genT.toFlag_dilate R.gen_len_row x t

theorem mean_toScore (x : R.generic A) :
    (A.toScore x).mean = A.dim * rk x :=
  R.genT.mean_toFlag R.gen_len_row x

theorem dist_toScore_sq (x y : R.generic A) :
    dist (A.toScore x) (A.toScore y) ^ 2 = A.dim * dist x y ^ 2 :=
  R.genT.dist_toFlag_sq R.gen_len_row x y

theorem continuous_toScore (A : Row R.B) : Continuous A.toScore :=
  R.genT.continuous_toFlag R.gen_len_row A

theorem continuous_ofScore (A : Row R.B) : Continuous A.ofScore :=
  R.genT.continuous_toFlag_symm R.gen_len_row A

theorem pairing_toScore (x y : R.generic A) :
    pairing (A.toScore x) (A.toScore y) = A.dim * pairing x y := by
  rw [pairing, ← toScore_zero A, pairing, dist_toScore_sq, dist_toScore_sq, dist_toScore_sq]
  ring

theorem dist_toScore (x y : R.generic A) :
    dist (A.toScore x) (A.toScore y) = √A.dim * dist x y := by
  rw [← Real.sqrt_sq dist_nonneg, dist_toScore_sq, Real.sqrt_mul A.dim_pos.le,
    Real.sqrt_sq dist_nonneg]

theorem ofScore_mul (A B : Row R.B) (x : Score2 A.bdl.Cut) (y : Score2 B.bdl.Cut) :
    (A * B).ofScore (x.tensor y) = R.generic.mul (A.ofScore x) (B.ofScore y) :=
  (A * B).toScore.injective (toScore_mul (A.ofScore x) (B.ofScore y)).symm

theorem ofScore_sum (h : A.Same B) (x : Score2 A.bdl.Cut) (y : Score2 B.bdl.Cut) :
    h.sum.ofScore (x.prod y) = R.generic.sum h (A.ofScore x) (B.ofScore y) :=
  h.sum.toScore.injective (toScore_sum h (A.ofScore x) (B.ofScore y)).symm

end Row
end OAI.NumberTheory.Langlands
