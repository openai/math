module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Puff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WAtom.Macro

/-! # White-coordinate tests for coefficient macros -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 P3 SharedCat _root_.CategoryTheory CategoryTheory
open scoped _root_.Matrix Kronecker

namespace WW
variable {L : Type} (x : WW L) (bg : Option (WW L))

lemma uniform_put_unit : Uniform (bg.getD 1) (onRight 1 bg) (put 1 bg ℤ ()) := by
  cases bg with
  | none => exact Uniform.base ..
  | some z =>
    constructor
    · simp
    intro R _ D
    rw [map_put]
    ext i j
    rw [mul_put_apply, Matrix.mul_apply]
    rcases i with ⟨⟨⟩,i⟩
    simp only [put_apply, pairRight_some_apply]
    simp
    change (∑ x : z.ι, if ((),i) = ((),x) then z.act D x j else 0) = _
    simp

variable {R : Type*} [Semiring R] (v : x.ι → R)

lemma putVec_right :
    rightMat 1 x bg (x.putVec none v) * put 1 bg R () = x.putVec bg v := by
  ext i j
  obtain ⟨i,rfl⟩ := (x.pairRight bg).surjective i
  rw [mul_put_apply, rightMat_apply, putVec_apply, putVec_none_apply]

lemma takeVec_right :
    take 1 bg R () * rightMat x 1 bg (x.takeVec none v) = x.takeVec bg v := by
  ext i j
  obtain ⟨j,rfl⟩ := (x.pairRight bg).surjective j
  rw [take_mul_apply, rightMat_apply, takeVec_apply, takeVec_none_apply]

end WW

namespace Sense

variable {I : Type} {R : Realization} {p : Nat.Primes} {S : Sense R p I}
variable {x y z : Wrd I} {i : I}

lemma Dyed.mul {F M G N} (h : S.Dyed i y z G N) (k : S.Dyed i x y F M) :
    S.Dyed i x z (G * F) (N * M) := by
  unfold Dyed
  rw [Matrix.castInt_mul, Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, h,
    Matrix.mul_assoc, k, Matrix.mul_assoc]

lemma Dyed.putVec {v w}
    (h : S.Dyed i 1 x (x.putVec none v) (x.putVec none w))
    (bg : Option (Wrd I)) :
    S.Dyed i _ _ (x.putVec bg v) (x.putVec bg w) := by
  have u := S.dyed_uniform i (WW.uniform_put_unit bg)
  rw [Matrix.castInt, WW.map_put] at u
  simpa only [WW.putVec_right] using (h.right bg).mul u

lemma Dyed.takeVec {v w}
    (h : S.Dyed i x 1 (x.takeVec none v) (x.takeVec none w))
    (bg : Option (Wrd I)) :
    S.Dyed i _ _ (x.takeVec bg v) (x.takeVec bg w) := by
  have u := S.dyed_uniform i (WW.uniform_put_unit bg).transpose
  rw [WW.transpose_put, Matrix.castInt, WW.map_take] at u
  simpa only [WW.takeVec_right] using u.mul (h.right bg)

variable [Finite I] [LinearOrder I] [R.World] (ps : List (Cut (STw p I)))

lemma Dyed.coeff {F M} (h : S.Dyed i x y F M)
    (k : (WAtom.coeff x y F).op.Ready S) :
    S.Tints i (((WAtom.coeff x y F).op.eval S ps).relax (by simp)).nat M := by
  apply Tints.eval (by simp) k h
  simp [WOp.testMat]
  ext; simp

end Sense

lemma WAtom.onRight_coeff {I : Type} (x y : Wrd I) (bg : Option (Wrd I))
    (F : Matrix y.ι x.ι ℤ) :
    (coeff x y F).onRight bg = coeff _ _ (WW.rightMat x y bg F) := by
  cases bg
  · rfl
  · exact right_coeff ..

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
