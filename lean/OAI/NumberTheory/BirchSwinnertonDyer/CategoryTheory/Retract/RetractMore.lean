module

public import Mathlib.CategoryTheory.Retract
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair

/-!
# Commutation with retractions

Pullbacks and exact sequences pass to retracts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Retract

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CategoryTheory _root_.CategoryTheory.Retract

open Limits

variable {C : Type*} [Category* C]
  {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
  (p : Retract X₁ Y₁) (q : Retract X₂ Y₂)

structure Comm (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) : Prop where
  i : p.i ≫ g = f ≫ q.i
  r : g ≫ q.r = p.r ≫ f

attribute [reassoc] Comm.i Comm.r

variable {p q} {f : X₁ ⟶ X₂} {g : Y₁ ⟶ Y₂}

theorem Comm.mono (h : p.Comm q f g) (hg : Mono g) : Mono f :=
  mono_of_mono_fac h.i.symm

theorem Comm.epi (h : p.Comm q f g) (hg : Epi g) : Epi f :=
  epi_of_epi_fac h.r.symm

variable {r : Retract X₃ Y₃} {f' : X₂ ⟶ X₃} {g' : Y₂ ⟶ Y₃}

theorem Comm.comp (h : p.Comm q f g) (h' : q.Comm r f' g') :
    p.Comm r (f ≫ f') (g ≫ g') :=
  ⟨by rw [h.i_assoc, h'.i, Category.assoc],
   by rw [Category.assoc, h'.r, h.r_assoc]⟩

theorem Comm.isPullback {X₄ Y₄ : C} {s : Retract X₄ Y₄}
    {f₂ : X₁ ⟶ X₄} {f₃ : X₄ ⟶ X₃}
    {g₂ : Y₁ ⟶ Y₄} {g₃ : Y₄ ⟶ Y₃}
    (h : p.Comm q f g) (h₂ : p.Comm s f₂ g₂)
    (h' : q.Comm r f' g') (h₃ : s.Comm r f₃ g₃)
    (e : IsPullback g g₂ g' g₃) :
    IsPullback f f₂ f' f₃ := by
  apply IsPullback.mk'
  · rw [← cancel_mono r.i, ← (h.comp h').i, ← (h₂.comp h₃).i, e.w]
  · intro T a b hab hab₂
    rw [← cancel_mono p.i]
    apply e.hom_ext
    · simp only [Category.assoc, h.i]
      rw [← Category.assoc, hab, Category.assoc]
    · simp only [Category.assoc, h₂.i]
      rw [← Category.assoc, hab₂, Category.assoc]
  · intro T a b hab
    have hh : (a ≫ q.i) ≫ g' = (b ≫ s.i) ≫ g₃ := by
      simp only [Category.assoc, h'.i, h₃.i]
      rw [← Category.assoc, hab, Category.assoc]
    refine ⟨e.lift _ _ hh ≫ p.r, ?_, ?_⟩
    · rw [Category.assoc, ← h.r]; simp
    · rw [Category.assoc, ← h₂.r]; simp

variable [Abelian C]

theorem Comm.exactPair (h : p.Comm q f g) (h' : q.Comm r f' g') (e : ExactPair g g') :
    ExactPair f f' := by
  have z : f ≫ f' = 0 := by
    rw [← cancel_mono r.i, ← (h.comp h').i, e.zero, comp_zero, zero_comp]
  refine ⟨z, (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).mpr ?_⟩
  change kernel.ι f' ≫ cokernel.π f = 0
  have hz : (kernel.ι f' ≫ q.i) ≫ (q.r ≫ cokernel.π f) = 0 := by
    apply e.comp_eq_zero
    · rw [Category.assoc, h'.i, ← Category.assoc, kernel.condition, zero_comp]
    · rw [h.r_assoc, cokernel.condition, comp_zero]
  rwa [Category.assoc, q.retract_assoc] at hz

theorem Comm.isSES (h : p.Comm q f g) (h' : q.Comm r f' g') (e : IsSES g g') :
    IsSES f f' :=
  ⟨h.exactPair h' e.toExactPair, h.mono e.mono, h'.epi e.epi⟩

end OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Retract
