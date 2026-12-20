module

public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Charge

/-!
# Uniform signs
-/

noncomputable section
open scoped BigOperators

namespace OAI.NumberTheory.BSD.RADCOM.PermCharge
public section

theorem eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

@[simp] theorem signVal_zero : signVal 0 = 1 := by simp [signVal]
@[simp] theorem signVal_one : signVal 1 = -1 := by simp [signVal]

@[simp] theorem signVal_sq (x : ZMod 2) : signVal x ^ 2 = 1 := by
  rcases eq_zero_or_one x with rfl|rfl <;> simp

@[simp] theorem signVal_mul_self (x : ZMod 2) : signVal x * signVal x = 1 := by
  rw [← sq, signVal_sq]

@[simp] theorem abs_signVal (x : ZMod 2) : |signVal x| = 1 := by
  rcases eq_zero_or_one x with rfl|rfl <;> simp

theorem signVal_add (x y : ZMod 2) :
    signVal (x + y) = signVal x * signVal y := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rcases eq_zero_or_one x with rfl|rfl <;>
    rcases eq_zero_or_one y with rfl|rfl <;> simp [h]

variable {ι : Type*}

@[expose] def signVec (q : ι → ZMod 2) : ι → ℝ := fun i ↦ signVal (q i)

theorem signVec_apply (q : ι → ZMod 2) (i : ι) :
    signVec q i = signVal (q i) := rfl

@[simp] theorem signVec_sq (q : ι → ZMod 2) (i : ι) : signVec q i ^ 2 = 1 :=
  signVal_sq _

@[simp] theorem signVec_mul_self (q : ι → ZMod 2) (i : ι) :
    signVec q i * signVec q i = 1 := signVal_mul_self _

@[simp] theorem abs_signVec (q : ι → ZMod 2) (i : ι) : |signVec q i| = 1 :=
  abs_signVal _

variable [Fintype ι] [DecidableEq ι]

private theorem cancel (e : ι → ZMod 2) {f : (ι → ZMod 2) → ℝ}
    (h : ∀ q, f (q + e) = -f q) : 𝔼 q, f q = 0 := by
  have : 𝔼 q, -f q = 𝔼 q, f q :=
    Fintype.expect_equiv (Equiv.addRight e) _ _ (fun q ↦ (h q).symm)
  rw [Finset.expect_neg_distrib] at this
  linarith

theorem expect_signVec (i : ι) : 𝔼 q, signVec q i = 0 := by
  apply cancel (fun _ ↦ 1)
  simp [signVec_apply, signVal_add]

theorem expect_signVec_mul (i j : ι) :
    𝔼 q, signVec q i * signVec q j = if i = j then 1 else 0 := by
  split
  · subst j; simp
  · rename_i hij
    apply cancel (fun k ↦ if k = j then 1 else 0)
    simp [signVec_apply, signVal_add, hij]

end
end OAI.NumberTheory.BSD.RADCOM.PermCharge
