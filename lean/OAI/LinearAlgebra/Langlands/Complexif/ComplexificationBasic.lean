module

public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic.Module

/-!
# Complexification of real vector spaces

Coordinates `re im` throughout. Basic algebraic API; the norm is in
`OAI.LinearAlgebra.Langlands.Complexif.Norm`.
-/

@[expose] public section

noncomputable section

namespace OAI.LinearAlgebra.Langlands

/-- Algebraic complexification, in real and imaginary coordinates. -/
@[ext]
structure Complexif (E : Type*) where
  re : E
  im : E

namespace Complexif

variable {E F V : Type*}

/-- Equivalence with pairs. -/
def pair : Complexif E ≃ E × E where
  toFun z := (z.re, z.im)
  invFun p := ⟨p.1, p.2⟩

attribute [simp] mk.injEq

variable [AddCommGroup E]

instance : AddCommGroup (Complexif E) := pair.addCommGroup

@[simp] lemma zero_re : (0 : Complexif E).re = 0 := rfl
@[simp] lemma zero_im : (0 : Complexif E).im = 0 := rfl
@[simp] lemma add_re (x y : Complexif E) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : Complexif E) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : Complexif E) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : Complexif E) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : Complexif E) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : Complexif E) : (x - y).im = x.im - y.im := rfl

variable [Module ℝ E] [AddCommGroup F] [Module ℝ F] [AddCommGroup V] [Module ℂ V]

instance : SMul ℂ (Complexif E) where
  smul z x := ⟨z.re • x.re - z.im • x.im, z.re • x.im + z.im • x.re⟩

@[simp] lemma smul_re (z : ℂ) (x : Complexif E) :
    (z • x).re = z.re • x.re - z.im • x.im := rfl

@[simp] lemma smul_im (z : ℂ) (x : Complexif E) :
    (z • x).im = z.re • x.im + z.im • x.re := rfl

instance : Module ℂ (Complexif E) where
  one_smul x := by ext <;> simp
  mul_smul z w x := by ext <;> simp <;> module
  smul_zero z := by ext <;> simp
  smul_add z x y := by ext <;> simp <;> module
  add_smul z w x := by ext <;> simp <;> module
  zero_smul x := by ext <;> simp

@[simp] lemma real_smul_re (r : ℝ) (x : Complexif E) : (r • x).re = r • x.re := by
  change ((r : ℂ) • x).re = _
  rw [smul_re]; simp

@[simp] lemma real_smul_im (r : ℝ) (x : Complexif E) : (r • x).im = r • x.im := by
  change ((r : ℂ) • x).im = _
  rw [smul_im]; simp

/-- Real component. -/
def reLM : Complexif E →ₗ[ℝ] E where
  toFun := re
  map_add' := add_re
  map_smul' := real_smul_re

/-- Imaginary component. -/
def imLM : Complexif E →ₗ[ℝ] E where
  toFun := im
  map_add' := add_im
  map_smul' := real_smul_im

/-- Inclusion of the real space. -/
def incl : E →ₗ[ℝ] Complexif E where
  toFun x := ⟨x, 0⟩
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

@[simp] lemma incl_re (x : E) : (incl x).re = x := rfl
@[simp] lemma incl_im (x : E) : (incl x).im = 0 := rfl

lemma re_add_im (x : Complexif E) : incl x.re + Complex.I • incl x.im = x := by
  ext <;> simp

lemma hom_ext {f g : Complexif E →ₗ[ℂ] V} (h : ∀ x, f (incl x) = g (incl x)) : f = g := by
  ext x
  rw [← x.re_add_im]
  simp only [map_add, map_smul, h]

/-- Complexification of a real-linear map. -/
def map (f : E →ₗ[ℝ] F) : Complexif E →ₗ[ℂ] Complexif F where
  toFun x := ⟨f x.re, f x.im⟩
  map_add' x y := by ext <;> simp
  map_smul' z x := by ext <;> simp

@[simp] lemma map_re (f : E →ₗ[ℝ] F) (x : Complexif E) : (map f x).re = f x.re := rfl
@[simp] lemma map_im (f : E →ₗ[ℝ] F) (x : Complexif E) : (map f x).im = f x.im := rfl

/-- Extension of a real-linear map to a complex vector space. -/
def lift (f : E →ₗ[ℝ] V) : Complexif E →ₗ[ℂ] V where
  toFun x := f x.re + Complex.I • f x.im
  map_add' x y := by simp; module
  map_smul' z x := by
    simp only [smul_re, smul_im, map_sub, map_add, map_smul, RingHom.id_apply]
    conv_rhs => rw [← Complex.re_add_im z, add_smul, mul_smul]
    simp only [smul_add, Complex.coe_smul, smul_smul, Complex.I_mul_I]
    module

lemma lift_apply (f : E →ₗ[ℝ] V) (x : Complexif E) :
    lift f x = f x.re + Complex.I • f x.im := rfl

@[simp]
lemma lift_incl (f : E →ₗ[ℝ] V) (x : E) : lift f (incl x) = f x := by
  simp [lift_apply]

/-- Conjugation. -/
def conj : Complexif E →ₗ⋆[ℂ] Complexif E where
  toFun x := ⟨x.re, -x.im⟩
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' z x := by ext <;> simp; module

@[simp] lemma conj_re (x : Complexif E) : (conj x).re = x.re := rfl
@[simp] lemma conj_im (x : Complexif E) : (conj x).im = -x.im := rfl
@[simp] lemma conj_conj (x : Complexif E) : conj (conj x) = x := by ext <;> simp

end Complexif

end OAI.LinearAlgebra.Langlands
