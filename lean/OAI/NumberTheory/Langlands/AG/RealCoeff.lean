module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Real coefficients with rationality
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open scoped TensorProduct

abbrev RealCoeff (M : Type*) [AddCommGroup M] := ℝ ⊗[ℤ] M

namespace RealCoeff

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {V : Type*} [AddCommGroup V] [Module ℝ V]

def of : M →+ RealCoeff M := (TensorProduct.mk ℤ ℝ M 1).toAddMonoidHom

def lift (f : M →+ V) : RealCoeff M →ₗ[ℝ] V :=
  LinearMap.liftBaseChange _ f.toIntLinearMap

@[simp] lemma lift_of (f : M →+ V) (x : M) : lift f (of x) = f x := by
  rw [lift, show of x = (1:ℝ) ⊗ₜ[ℤ] x from rfl, LinearMap.liftBaseChange_tmul, one_smul]
  rfl

def map (f : M →+ N) : RealCoeff M →ₗ[ℝ] RealCoeff N :=
  lift (of.comp f)

@[simp] lemma map_of (f : M →+ N) (x : M) : map f (of x) = of (f x) := lift_of _ _

@[elab_as_elim]
lemma inductionOn {motive : RealCoeff M → Prop} (x : RealCoeff M)
    (of' : ∀ a, motive (of a))
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (r : ℝ) x, motive x → motive (r • x)) : motive x :=
  TensorProduct.inductionOn x (fun r a => by
    have h : r • of a = r ⊗ₜ[ℤ] a := by
      rw [show of a = (1:ℝ) ⊗ₜ[ℤ] a from rfl, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [← h]
    exact smul _ _ (of' a)) add

lemma ext {f g : RealCoeff M →ₗ[ℝ] V} (h : ∀ x, f (of x) = g (of x)) : f = g := by
  refine LinearMap.ext fun x => ?_
  induction x using inductionOn with
  | of' => exact h _
  | add _ _ a b => rw [map_add,map_add,a,b]
  | smul _ _ a => rw [map_smul,map_smul,a]

lemma torsion {x : M} (h : of x = 0) : ∃ n : ℕ, 0 < n ∧ n • x = 0 := by
  by_contra! c
  let f : ℤ →ₗ[ℤ] M := LinearMap.toSpanSingleton _ _ x
  have hi : Function.Injective f := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    have hf (n : ℕ) : f ↑n = n • x := by simp [f]
    rintro (n|n) hn
    · change f ↑n = 0 at hn
      rw [hf] at hn
      by_cases h' : n = 0
      · simp [h']
      · exact (c n (Nat.pos_of_ne_zero h') hn).elim
    · rw [show Int.negSucc n = -((n.succ:ℕ) : ℤ) from rfl, map_neg,neg_eq_zero] at hn
      exact (c (n+1) (by omega) (by rwa [hf] at hn)).elim
  have h' : (1:ℝ) ⊗ₜ[ℤ] (1:ℤ) = 0 := by
    apply Module.Flat.lTensor_preserves_injective_linearMap f hi
    rw [map_zero, LinearMap.lTensor_tmul, show f 1 = x by simp [f]]
    exact h
  replace h' := congrArg (TensorProduct.rid ℤ ℝ) h'
  simp at h'

lemma of_eq_of {x y : M} : of x = of y ↔ ∃ n : ℕ, 0 < n ∧ n • x = n • y := by
  constructor
  · intro h
    obtain ⟨n,a,b⟩ := torsion (x := x - y) (by rw [map_sub,h,sub_self])
    exact ⟨n,a,by rwa [smul_sub,sub_eq_zero] at b⟩
  · rintro ⟨n,a,b⟩
    apply (smul_right_inj (show (n:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr a.ne')).mp
    rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,← map_nsmul,← map_nsmul,b]

/-- Rational span -/
def Rational (x : RealCoeff M) := ∃ n : ℕ, 0 < n ∧ ∃ a, n • x = of a

lemma rational_of (a : M) : Rational (of a) := ⟨1,one_pos,a,one_smul _ _⟩

lemma rational_zero : Rational (0 : RealCoeff M) := by simpa using rational_of (0:M)

variable {x y : RealCoeff M}

lemma Rational.add : Rational x → Rational y → Rational (x+y) := by
  rintro ⟨n,hn,a,h⟩ ⟨m,hm,b,j⟩
  refine ⟨m*n,mul_pos hm hn,m • a + n • b,?_⟩
  rw [smul_add,mul_smul,h,mul_comm,mul_smul,j,map_add,map_nsmul,map_nsmul]

lemma Rational.smul (q : ℚ) : Rational x → Rational (q • x) := by
  rintro ⟨n,hn,a,h⟩
  refine ⟨q.den*n,mul_pos q.den_pos hn,q.num • a,?_⟩
  rw [mul_smul, smul_comm n q, ← Nat.cast_smul_eq_nsmul ℚ, ← mul_smul, Rat.den_mul_eq_num,
    h, Int.cast_smul_eq_zsmul, map_zsmul]

lemma Rational.neg (h : Rational x) : Rational (-x) := by simpa using h.smul (-1)

lemma Rational.sub (h : Rational x) (j : Rational y) : Rational (x-y) := by
  rw [sub_eq_add_neg]; exact h.add j.neg

def rationalSubmodule : Submodule ℚ (RealCoeff M) where
  carrier := {x | Rational x}
  zero_mem' := rational_zero
  add_mem' := Rational.add
  smul_mem' q _ := Rational.smul q

lemma Rational.map (f : M →+ N) : Rational x → Rational (map f x) :=
  fun ⟨n,h,a,i⟩ => ⟨n,h,f a,by rw [← map_nsmul,i,map_of]⟩

end RealCoeff
end OAI.NumberTheory.Langlands.AG
