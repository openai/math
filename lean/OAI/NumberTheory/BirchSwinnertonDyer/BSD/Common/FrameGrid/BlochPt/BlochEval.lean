module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FrameGrid.Interchange
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace FrameGrid.BlochPt
variable {R A B : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B]
  {ι : Type} [Fintype ι]
  {P : FrameGrid R A B} {q : ι → B}

/-- Evaluation against an integer covector (vertical combination). -/
def eval (x : P.BlochPt q) (m : ι → ℤ) : P.E :=
  P.v.sum x.base (fun i => P.v.mul (m i) (x.frame i))

variable (x y : P.BlochPt q) (m n : ι → ℤ)

@[simp] theorem fst_eval : P.fst (x.eval m) = x.base := by simp [eval]

@[simp] theorem snd_eval : P.snd (x.eval m) = ∑ i, m i • q i := by simp [eval]

@[simp] theorem add_eval : (x+y).eval m = P.h.add (x.eval m) (y.eval m) := by
  simp [eval,P.vmul_hadd,P.vsum_hadd]

@[simp] theorem zero_eval :
    (0 : P.BlochPt q).eval m = P.h.zero (∑ i, m i • q i) := by simp [eval]

@[simp] theorem eval_add : x.eval (m+n) = P.v.add (x.eval m) (x.eval n) := by
  apply P.v.ext <;> simp [eval,add_zsmul,Finset.sum_add_distrib]

@[simp] theorem eval_zero : x.eval 0 = P.v.zero x.base := by
  apply P.v.ext <;> simp [eval]

@[simp] theorem zsmul_eval (k : ℤ) : (k • x).eval m = P.h.mul k (x.eval m) := by
  unfold eval
  rw [P.hmul_vsum _ (by simp)]
  simp [P.hmul_vmul]

@[simp] theorem nsmul_eval (k : ℕ) : (k • x).eval m = P.h.mul k (x.eval m) := by
  simpa using x.zsmul_eval m k

@[simp] theorem eval_zsmul (k : ℤ) : x.eval (k • m) = P.v.mul k (x.eval m) := by
  apply P.v.ext <;> simp [eval,mul_zsmul,Finset.smul_sum]

@[simp] theorem eval_nsmul (k : ℕ) : x.eval (k • m) = P.v.mul k (x.eval m) := by
  simpa using x.eval_zsmul m k

@[simp] theorem eval_single [DecidableEq ι] (i : ι) (k : ℤ) :
    x.eval (Pi.single i k) = P.v.mul k (x.frame i) := by
  apply P.v.ext <;> simp [eval,Pi.single_apply]

theorem torus_eval (t) :
    (torus P q t).eval m =
      (∑ i, m i • t i).toMul • P.h.zero (∑ i, m i • q i) := by
  simp only [eval,torus_frame,P.v_mul_smul,P.vmul_hzero,torus_base]
  rw [P.v_sum_smul _ (by simp), P.vsum_hzero]
  simp

end FrameGrid.BlochPt
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
