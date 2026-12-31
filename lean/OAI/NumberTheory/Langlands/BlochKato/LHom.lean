module

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Basic.Real.Basic

/-! # Real linear lattice homomorphisms -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

variable (E F H : Type*) [AddCommGroup E] [AddCommGroup F] [AddCommGroup H]
  [Module ℝ E] [Module ℝ F] [Module ℝ H] [Lattice E] [Lattice F] [Lattice H]

/-- Bundled real linear lattice homomorphism. -/
structure LHom extends E →ₗ[ℝ] F where
  map_sup' : ∀ x y, toFun (x ⊔ y) = toFun x ⊔ toFun y
  map_inf' : ∀ x y, toFun (x ⊓ y) = toFun x ⊓ toFun y

namespace LHom

variable {E F H}

instance : FunLike (LHom E F) E F where
  coe f := f.toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ h; congr; exact DFunLike.coe_injective h

instance : LinearMapClass (LHom E F) ℝ E F where
  map_add f := f.map_add'
  map_smulₛₗ f := f.map_smul'

instance : LatticeHomClass (LHom E F) E F where
  map_sup := map_sup'
  map_inf := map_inf'

@[ext] theorem ext {f g : LHom E F} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

@[simp] theorem coe_toLinearMap (f : LHom E F) : ⇑f.toLinearMap = f := rfl

theorem monotone (f : LHom E F) : Monotone f := OrderHomClass.monotone _

theorem nonneg (f : LHom E F) {x} (h : 0 ≤ x) : 0 ≤ f x := by simpa using f.monotone h

/-- Composite. -/
def comp (f : LHom F H) (g : LHom E F) : LHom E H where
  toLinearMap := f.toLinearMap.comp g.toLinearMap
  map_sup' x y := show f (g _) = _ by rw [map_sup, map_sup]; rfl
  map_inf' x y := show f (g _) = _ by rw [map_inf, map_inf]; rfl

@[simp] theorem comp_apply (f : LHom F H) (g : LHom E F) (x : E) :
    f.comp g x = f (g x) := rfl

end LHom
end OAI.NumberTheory.Langlands.BlochKato
