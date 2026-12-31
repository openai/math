module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Module

/-!
# Twist coefficients

The component formula `spin z f i` for multiplication by `z` on real
pairs (false = real, true = imaginary). For the forced Jordan argument,
including ray steering and twist-periodic echoes in the wedge. Works on
unbundled fields such as solutions and stresses; one row of real
coefficients independent of which space we're in.

Not to be confused with `Duet.spin`, the complex structure (continuous
linear map) used with high-frequency oscillations.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH

set_option autoImplicit false

/-- Realification of multiplication by a complex number. -/
def row (z : ℂ) (i j : Bool) : ℝ :=
  if i = j then z.re else if i then z.im else -z.im

/-- Twist by z, component i. -/
def spin {A : Type} [SMul ℝ A] [Add A]
    (z : ℂ) (f : Bool → A) (i : Bool) : A :=
  row z i false • f false + row z i true • f true

theorem spin_false {A : Type} [AddCommGroup A] [Module ℝ A] (z : ℂ) (f : Bool → A) :
    spin z f false = z.re • f false - z.im • f true := by
  simp [spin, row, sub_eq_add_neg]

theorem spin_true {A : Type} [Add A] [SMul ℝ A] (z : ℂ) (f : Bool → A) :
    spin z f true = z.im • f false + z.re • f true := rfl

variable {A B : Type} [AddCommGroup A] [Module ℝ A]
  [AddCommGroup B] [Module ℝ B]

lemma spin_mul (z w : ℂ) (a : Bool → A) :
    spin z (spin w a) = spin (z*w) a := by
  funext i
  cases i <;> simp only [spin_false, spin_true, Complex.mul_re, Complex.mul_im] <;> module

lemma spin_one (a : Bool → A) : spin 1 a = a := by
  funext i; cases i <;> simp [spin_false, spin_true]

lemma spin_linear (z : ℂ) : IsLinearMap ℝ (spin (A := A) z) where
  map_add x y := by
    funext i
    simp only [spin, Pi.add_apply, smul_add]
    exact add_add_add_comm ..
  map_smul r x := by
    funext i
    simp only [spin, Pi.smul_apply, smul_add]
    rw [smul_comm _ r, smul_comm _ r]

/-- Automorphism of pairs. -/
def spinner {z : ℂ} (hz : z ≠ 0) : (Bool → A) ≃ₗ[ℝ] (Bool → A) where
  toFun := spin z
  map_add' := (spin_linear z).map_add
  map_smul' := (spin_linear z).map_smul
  invFun := spin z⁻¹
  left_inv a := by rw [spin_mul, inv_mul_cancel₀ hz, spin_one]
  right_inv a := by rw [spin_mul, mul_inv_cancel₀ hz, spin_one]

variable (z : ℂ)

lemma spin_apply {ι : Type} (f : Bool → ι → A) (i) (x) :
    spin z f i x = spin z (fun j => f j x) i := rfl

lemma spin_add (x y : Bool → A) (i) :
    spin z (fun j => x j + y j) i = spin z x i + spin z y i :=
  congrFun ((spin_linear z).map_add x y) i

lemma spin_sub (x y : Bool → A) (i) :
    spin z (fun j => x j - y j) i = spin z x i - spin z y i :=
  congrFun ((spin_linear z).map_sub x y) i

lemma spin_smul (r : ℝ) (x : Bool → A) (i) :
    spin z (fun j => r • x j) i = r • spin z x i :=
  congrFun ((spin_linear z).map_smul r x) i

lemma map_spin_linear {f : A → B} (hf : IsLinearMap ℝ f) (x : Bool → A) (i) :
    f (spin z x i) = spin z (fun j => f (x j)) i := by
  unfold spin
  rw [hf.map_add, hf.map_smul, hf.map_smul]

lemma map_spin {F : Type} [FunLike F A B] [LinearMapClass F ℝ A B]
    (f : F) (x : Bool → A) (i) :
    f (spin z x i) = spin z (fun j => f (x j)) i :=
  map_spin_linear z ⟨map_add f, map_smul f⟩ x i

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH
