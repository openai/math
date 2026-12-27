module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Free vector spaces and subquotients

In `Free` a vector is a finitely supported family of rational coefficients.
The vectors `dot` supported at a single index form the standard basis.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

noncomputable section

namespace BSD.P6.PathMark.Paint


abbrev Free (α : Type*) := α →₀ ℚ

variable {α β γ : Type*} {M N P : Type*} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N] [AddCommGroup P] [Module ℚ P]

def dot (a : α) : Free α := Finsupp.single a 1

namespace Free

theorem expansion (x : Free α) : ∑ a ∈ x.support, x a • dot a = x := by
  simp [dot, Finsupp.smul_single]
  exact Finsupp.sum_single x

@[elab_as_elim] theorem supportInd {motive : Free α → Prop}
    (x : Free α) (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (c : ℚ) x, motive x → motive (c • x))
    (atom : ∀ a ∈ x.support, motive (dot a)) : motive x := by
  rw [← expansion x]
  exact Finset.sum_induction _ _ (fun _ _ => add _ _) zero
    (fun i hi => smul _ _ (atom i hi))

@[elab_as_elim] theorem ind {motive : Free α → Prop}
    (x : Free α) (atom : ∀ a, motive (dot a))
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (c : ℚ) x, motive x → motive (c • x)) : motive x :=
  supportInd x zero add smul (fun a _ => atom a)

def lift (f : α → M) : Free α →ₗ[ℚ] M := Finsupp.lift _ _ _ f

@[simp] theorem lift_dot (f : α → M) (a : α) : lift f (dot a) = f a := by
  simp [lift, dot]

def map (f : α → β) : Free α →ₗ[ℚ] Free β := Finsupp.lmapDomain _ _ f

@[simp] theorem map_dot (f : α → β) (a) : map f (dot a) = dot (f a) :=
  Finsupp.mapDomain_single

theorem inj {f : α → β} (hf : Function.Injective f) :
    Function.Injective (map f) := Finsupp.mapDomain_injective hf

theorem map_map (f : α → β) (g : β → γ) (x) :
    map g (map f x) = map (g ∘ f) x := by
  induction x using ind <;> simp_all

end Free

def aug : Free α →ₗ[ℚ] ℚ := Free.lift fun _ => 1

@[simp] theorem aug_dot (a : α) : aug (dot a) = 1 := Free.lift_dot ..

@[simp] theorem aug_map (f : α → β) (x) : aug (Free.map f x) = aug x := by
  induction x using Free.ind <;> simp_all

theorem Free.map_const (b : β) (x : Free α) :
    map (fun _ => b) x = aug x • dot b := by
  induction x using Free.ind <;> simp_all [add_smul, mul_smul]

/-! ### Subquotients -/

structure Ringlet (M : Type*) [AddCommGroup M] [Module ℚ M] where
  cy : Submodule ℚ M
  ex : Submodule ℚ M

namespace Ringlet

variable (A : Ringlet M)

def den := A.ex.comap A.cy.subtype

abbrev H := A.cy ⧸ A.den

def mkH : A.cy →ₗ[ℚ] A.H := A.den.mkQ

theorem onto : Function.Surjective A.mkH := A.den.mkQ_surjective

theorem zero_iff (x : A.cy) : A.mkH x = 0 ↔ x.val ∈ A.ex := Submodule.Quotient.mk_eq_zero _

theorem eq_iff (x y : A.cy) : A.mkH x = A.mkH y ↔ x.val - y.val ∈ A.ex := by
  rw [← sub_eq_zero, ← map_sub, zero_iff]; rfl

def lift (f : A.cy →ₗ[ℚ] N) (hf : ∀ x : A.cy, x.val ∈ A.ex → f x = 0) : A.H →ₗ[ℚ] N :=
  A.den.liftQ f (fun _ => hf _)

@[simp] theorem lift_mkH (f : A.cy →ₗ[ℚ] N) (hf) (x) :
    A.lift f hf (A.mkH x) = f x := rfl

variable (B : Ringlet N) (C : Ringlet P)

def map (f : M →ₗ[ℚ] N) (hf : ∀ x ∈ A.cy, f x ∈ B.cy) (he : ∀ x ∈ A.ex, f x ∈ B.ex) :
    A.H →ₗ[ℚ] B.H :=
  A.lift (B.mkH.comp (f.restrict (fun {_} => hf _))) fun x hx =>
    (B.zero_iff _).mpr (he x hx)

@[simp] theorem map_mkH (f : M →ₗ[ℚ] N) (hf he) (x) :
    A.map B f hf he (A.mkH x) = B.mkH ⟨f x, hf x x.property⟩ := rfl

end Ringlet

def restrictPair (f : M →ₗ[ℚ] N →ₗ[ℚ] P) (A : Submodule ℚ M) (B : Submodule ℚ N)
    (C : Submodule ℚ P) (hf : ∀ x ∈ A, ∀ y ∈ B, f x y ∈ C) :
    A →ₗ[ℚ] B →ₗ[ℚ] C :=
  LinearMap.mk₂ ℚ (fun x y => ⟨f x y, hf x x.property y y.property⟩)
    (by intros; apply Subtype.ext; simp) (by intros; apply Subtype.ext; simp)
    (by intros; apply Subtype.ext; simp) (by intros; apply Subtype.ext; simp)

def Ringlet.pair (A : Ringlet M) (B : Ringlet N) (C : Ringlet P)
    (f : M →ₗ[ℚ] N →ₗ[ℚ] P)
    (hf : ∀ x ∈ A.cy, ∀ y ∈ B.cy, f x y ∈ C.cy)
    (hl : ∀ x ∈ A.ex, ∀ y ∈ B.cy, f x y ∈ C.ex)
    (hr : ∀ x ∈ A.cy, ∀ y ∈ B.ex, f x y ∈ C.ex) :
    A.H →ₗ[ℚ] B.H →ₗ[ℚ] C.H :=
  ((restrictPair f A.cy B.cy C.cy hf).compr₂ C.mkH).liftQ₂ A.den B.den
    (fun x hx => LinearMap.ext fun y =>
      (C.zero_iff _).mpr (hl x hx y y.property))
    (fun y hy => LinearMap.ext fun x =>
      (C.zero_iff _).mpr (hr x x.property y hy))

end BSD.P6.PathMark.Paint
end
end OAI.NumberTheory.BirchSwinnertonDyer
