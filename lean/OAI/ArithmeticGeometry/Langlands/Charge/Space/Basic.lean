module

public import Mathlib.Analysis.Complex.Basic

/-!
# Spaces of objects carrying bounded charges

Just enough structure on a family of objects to speak about charges: functions
additive with respect to triangles in the sense of P5, def:charge. Here we use
additionally a nonnegative real mass (in applications mass at one price), and charges
of interest satisfy a mass bound.

No quotient by isomorphisms is needed. When forgetting from a category, triangles
include `tri x y 0` whenever `x ≅ y`, so charges automatically respect isomorphisms.
-/

@[expose] public section

namespace OAI.ArithmeticGeometry.Langlands.Charge

universe u v

structure Space where
  Obj : Type u
  tri : Obj → Obj → Obj → Prop
  mass : Obj → ℝ
  mass_nonneg (x : Obj) : 0 ≤ mass x

namespace Space

instance : CoeSort Space.{u} (Type u) := ⟨Obj⟩

variable (A : Space.{u}) {E : Type v}

def Additive [Add E] (f : A → E) : Prop :=
  ∀ ⦃x y z : A⦄, A.tri x y z → f y = f x + f z

def Bound [Norm E] (f : A → E) (c : ℝ) : Prop :=
  ∀ x, ‖f x‖ ≤ c * A.mass x

theorem Bound.mono {A : Space.{u}} [Norm E] {f : A → E} {c d : ℝ}
    (hf : A.Bound f c) (h : c ≤ d) : A.Bound f d :=
  fun x => (hf x).trans (mul_le_mul_of_nonneg_right h (A.mass_nonneg x))


/-- A complex charge of bounded norm. -/
structure BC where
  toFun : A → ℂ
  additive : A.Additive toFun
  bounded : ∃ c, A.Bound toFun c

variable {A}

instance : FunLike A.BC A ℂ where
  coe := BC.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

namespace BC

@[ext] theorem ext {f g : A.BC} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

theorem exists_pos_bound (f : A.BC) : ∃ c > 0, A.Bound f c := by
  obtain ⟨c, hc⟩ := f.bounded
  exact ⟨max c 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hc.mono (le_max_left _ _)⟩

instance : Zero A.BC :=
  ⟨⟨fun _ => 0, fun _ _ _ _ => (add_zero _).symm, 0, fun _ => by simp⟩⟩

@[simp] theorem zero_apply (x : A) : (0 : A.BC) x = 0 := rfl

end BC
end Space
end OAI.ArithmeticGeometry.Langlands.Charge
