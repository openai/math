module

public import Mathlib.RingTheory.Localization.Rat
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Rational tensor of an abelian group
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open scoped TensorProduct nonZeroDivisors

/-- Rationalization, implemented as scalar extension. -/
abbrev Rational (A : Type) [AddCommGroup A] := ℚ ⊗[ℤ] A

namespace Rational

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

def of : A →+ Rational A := (TensorProduct.mk ℤ ℚ A 1).toAddMonoidHom

local instance : IsLocalizedModule ℤ⁰ (TensorProduct.mk ℤ ℚ A 1) :=
  (isLocalizedModule_iff_isBaseChange ℤ⁰ ℚ _).mpr (TensorProduct.isBaseChange ..)

lemma den (p : Rational A) : ∃ (n : ℕ), 0 < n ∧ ∃ a, n • p = of a := by
  obtain ⟨⟨a, m, hm⟩, h⟩ := IsLocalizedModule.surj ℤ⁰ (TensorProduct.mk ℤ ℚ A 1) p
  change m • p = of a at h
  have hm' : 0 < m * m := mul_self_pos.mpr (nonZeroDivisors.ne_zero hm)
  refine ⟨(m*m).toNat, by omega, m • a, ?_⟩
  rw [map_zsmul, ← h, ← mul_smul, ← natCast_zsmul, Int.toNat_of_nonneg hm'.le]

lemma frac (p : Rational A) : ∃ (q : ℚ) (a : A), p = q • of a := by
  obtain ⟨n, hn, a, ha⟩ := den p
  refine ⟨(n : ℚ)⁻¹, a, ?_⟩
  rw [← ha, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by positivity)]

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

/-- Extend an additive map into a rational vector space. -/
def lift (f : A →+ E) : Rational A →ₗ[ℚ] E :=
  (TensorProduct.isBaseChange ℤ A ℚ).lift f.toIntLinearMap

@[simp]
lemma lift_of (f : A →+ E) (a : A) : lift f (of a) = f a :=
  (TensorProduct.isBaseChange ℤ A ℚ).lift_eq f.toIntLinearMap a

/-- Equality on integral points suffices. -/
lemma ext (f g : Rational A →ₗ[ℚ] E) (h : ∀ a, f (of a) = g (of a)) : f = g := by
  refine LinearMap.ext fun p => ?_
  obtain ⟨q, a, rfl⟩ := frac p
  rw [map_smul, map_smul, h]

def map (f : A →+ B) : Rational A →ₗ[ℚ] Rational B :=
  lift (of.comp f)

@[simp] lemma map_of (f : A →+ B) (a : A) : map f (of a) = of (f a) := lift_of _ _

lemma map_injective (f : A →+ B) (hf : Function.Injective f) : Function.Injective (map f) := by
  have e : (map f).restrictScalars ℤ =
      (IsLocalizedModule.map ℤ⁰ (TensorProduct.mk ℤ ℚ A 1) (TensorProduct.mk ℤ ℚ B 1))
        f.toIntLinearMap := by
    apply IsLocalizedModule.linearMap_ext ℤ⁰ (TensorProduct.mk ℤ ℚ A 1) (TensorProduct.mk ℤ ℚ B 1)
    ext a
    erw [LinearMap.comp_apply, LinearMap.comp_apply, IsLocalizedModule.map_apply]
    exact map_of f a
  suffices Function.Injective ((map f).restrictScalars ℤ) from this
  rw [e]
  exact IsLocalizedModule.map_injective _ _ _ _ hf

lemma bijective_pi {ι : Type} [Finite ι] {B : ι → Type} [∀ i, AddCommGroup (B i)]
    (f : ∀ i, A →+ B i) (hf : Function.Bijective (fun a i => f i a)) :
    Function.Bijective (fun p i => map (f i) p) := by
  classical
  cases nonempty_fintype ι
  let e : A ≃ₗ[ℤ] ∀ i, B i := .ofBijective (.pi fun i => (f i).toIntLinearMap) hf
  let e' := (e.baseChange ℤ ℚ _ _).trans (TensorProduct.piRight ℤ ℚ ℚ B)
  convert e'.bijective using 1
  funext p
  obtain ⟨q, a, rfl⟩ := frac p
  rw [map_smul]
  funext i
  rw [map_smul, map_of]
  simp [e', of, TensorProduct.piRightHom_tmul]
  rfl

/-- Extend a quadratic function from abelian group to rationalization by polarization. -/
lemma polarization (q : A → E) (hq : q 0 = 0)
    (hs : ∀ x y, q (x+y) + q (x-y) = q x + q x + q y + q y) :
    ∃ b : Rational A →ₗ[ℚ] Rational A →ₗ[ℚ] E,
      (∀ x y, b x y = b y x) ∧ ∀ x, b (of x) (of x) = q x := by
  let g (x y : A) := (1/2 : ℚ) • (q (x + y) - (q x + q y))
  have gc (x y) : g x y = g y x := by simp only [g, add_comm]
  have gz (x) : g x 0 = 0 := by simp [g, hq]
  have j (x y z) : g x (y+z) + g x (y-z) = g x y + g x y := by
    simp only [g, ← add_assoc, ← add_sub_assoc]
    linear_combination (norm := module)
      (1/2 : ℚ) • hs (x+y) z - (1/2 : ℚ) • hs y z
  have ga (x y z) : g x (y+z) = g x y + g x z := by
    have h := j x 0 (y-z)
    simp only [zero_add, zero_sub, neg_sub, gz] at h
    have i := j x z y
    rw [add_comm z y] at i
    linear_combination (norm := module) (1/2 : ℚ) • (j x y z + i - h)
  let f (x) : A →+ E := ⟨⟨g x, gz x⟩, ga x⟩
  let F : A →+ Rational A →ₗ[ℚ] E := {
    toFun x := lift (f x)
    map_zero' := by
      refine ext _ _ fun y => ?_
      rw [lift_of]
      exact (gc _ _).trans (gz y)
    map_add' := by
      intro x z
      refine ext _ _ fun y => ?_
      rw [LinearMap.add_apply, lift_of, lift_of, lift_of]
      change g _ _ = g _ _ + g _ _
      rw [gc, ga, gc x y, gc z y]
  }
  have e (x y) : lift F (of x) (of y) = g x y := by
    rw [lift_of]; exact lift_of (f x) y
  refine ⟨lift F, ?_, ?_⟩
  · intro x y
    obtain ⟨s, u, rfl⟩ := frac x
    obtain ⟨t, v, rfl⟩ := frac y
    simp only [map_smul, LinearMap.smul_apply, e]
    rw [gc, smul_comm]
  · intro x
    rw [e]
    have h := hs x x
    rw [sub_self, hq, add_zero] at h
    dsimp [g]
    rw [h]
    module

end Rational

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
