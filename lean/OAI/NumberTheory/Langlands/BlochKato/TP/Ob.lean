module

public import Mathlib.Algebra.Exact.Basic

/-!
# Plain modules and exact sequences (noncommutative coefficients allowed)
-/

@[expose] public section

noncomputable section

open Function

namespace OAI.NumberTheory.Langlands.BlochKato.TP

/-- Bundled module, without categories. -/
structure Ob (R : Type) [Ring R] where
  carrier : Type
  [add : AddCommGroup carrier]
  [modl : Module R carrier]

attribute [instance] Ob.add Ob.modl

variable {R : Type} [Ring R]

instance : CoeSort (Ob R) Type := ⟨Ob.carrier⟩

abbrev Ob.of (R : Type) [Ring R] (X : Type) [AddCommGroup X] [Module R X] : Ob R := ⟨X⟩

abbrev Ob.sub (X : Ob R) (A : Submodule R X) : Ob R := Ob.of R A
abbrev Ob.quot (X : Ob R) (A : Submodule R X) : Ob R := Ob.of R (X ⧸ A)
abbrev Ob.prod (X Y : Ob R) : Ob R := Ob.of R (X × Y)
abbrev Ob.pi {ι : Type} (X : ι → Ob R) : Ob R := Ob.of R (∀ i, X i)

def Ob.cast {X Y : Ob R} (h : X = Y) : X ≃ₗ[R] Y :=
  h ▸ LinearEquiv.refl R X

@[simp] theorem Ob.cast_rfl (X : Ob R) :
    Ob.cast (rfl : X = X) = LinearEquiv.refl R X := rfl

theorem Ob.cast_cast {X Y Z : Ob R} (a : X = Y) (b : Y = Z) (x : X) :
    Ob.cast b (Ob.cast a x) = Ob.cast (a.trans b) x := by
  subst Y Z; rfl

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C]

/-- Short exact sequence. -/
structure SES (f : A →ₗ[R] B) (g : B →ₗ[R] C) : Prop where
  inj : Injective f
  ex : Exact f g
  surj : Surjective g

theorem SES.zero {f : A →ₗ[R] B} {g : B →ₗ[R] C} (h : SES f g) (x : A) :
    g (f x) = 0 := h.ex.apply_apply_eq_zero x

theorem SES.sub (p : Submodule R A) : SES p.subtype p.mkQ := by
  refine ⟨Subtype.val_injective, ?_, p.mkQ_surjective⟩
  intro x
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  simp

end OAI.NumberTheory.Langlands.BlochKato.TP
