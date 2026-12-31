module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import Mathlib.GroupTheory.Index
import Mathlib.RepresentationTheory.Coinduced

/-!
# Induction: definition and elements

A small model of Mathlib's coinduction, to work with groups in arbitrary
universes. Rather than committing to a particular implementation of the
underlying vector space, we use evaluation, extensionality, and existence
of elements from functions satisfying the covariance condition.
-/

namespace OAI.NumberTheory.Langlands.FRep

open Representation

variable {k : Type} [Field k] {H G : Type*} [Group H] [Group G]

private theorem small_model {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) : ∃ Y : FRep k G, Nonempty (Y.ρ.Equiv ρ) := by
  let e := (Module.finBasis k V).equivFun
  let Y := FRep.of (((e.conjAlgEquiv k).toAlgHom.toMonoidHom).comp ρ)
  refine ⟨Y, ⟨Representation.Equiv.mk e.symm ?_⟩⟩
  intro g
  apply LinearMap.ext
  intro x
  exact e.symm_apply_apply _

variable (X : FRep k H) (f : H →* G) [f.range.FiniteIndex]

private theorem model : ∃ Y : FRep k G, Nonempty (Y.ρ.Equiv (coind f X.ρ)) := by
  suffices FiniteDimensional k (coindV f X.ρ) from small_model _
  let m : coindV f X.ρ →ₗ[k] (G ⧸ f.range → X) :=
    LinearMap.pi (fun x => LinearMap.proj x.out⁻¹) ∘ₗ (coindV f X.ρ).subtype
  apply FiniteDimensional.of_injective m
  intro F F' h
  apply Subtype.ext
  funext g
  let x : G ⧸ f.range := ↑g⁻¹
  have hx : (↑g⁻¹ : G ⧸ f.range) = ↑x.out := (Quotient.out_eq x).symm
  obtain ⟨a, ha⟩ := QuotientGroup.eq.mp hx
  have hg : g = f a * x.out⁻¹ := by rw [ha, inv_inv, mul_inv_cancel_right]
  have he : F.val x.out⁻¹ = F'.val x.out⁻¹ := congrFun h x
  rw [hg, F.property, F'.property, he]

public section
noncomputable section

/-- Induction along a homomorphism with finite-index range. More precisely
this is coinduction, i.e. `H`-equivariant functions on `G` with right
translation action. -/
def ind : FRep k G := (model X f).choose

private def modelEquiv : (X.ind f).ρ.Equiv (coind f X.ρ) :=
  (model X f).choose_spec.some

/-- Evaluation maps. -/
def indEval (g : G) : X.ind f →ₗ[k] X :=
  LinearMap.proj g ∘ₗ (coindV f X.ρ).subtype ∘ₗ (modelEquiv X f).toLinearMap

@[simp]
theorem indEval_mul (a : H) (g : G) (x : X.ind f) :
    X.indEval f (f a * g) x = X.ρ a (X.indEval f g x) :=
  (modelEquiv X f x).property a g

@[simp]
theorem indEval_ρ (g z : G) (x : X.ind f) :
    X.indEval f g ((X.ind f).ρ z x) = X.indEval f (g * z) x := by
  let e := modelEquiv X f
  have h : e ((X.ind f).ρ z x) = coind f X.ρ z (e x) :=
    LinearMap.congr_fun (e.isIntertwining' z) x
  exact congrArg (fun y => y.val g) h

variable {X f}

theorem ind_ext {x y : X.ind f} (h : ∀ g, X.indEval f g x = X.indEval f g y) : x = y :=
  (modelEquiv X f).toLinearEquiv.injective (Subtype.ext (funext h))

/-- Build an element of an induction from a function. -/
def indMk (F : G → X) (h : ∀ a g, F (f a * g) = X.ρ a (F g)) : X.ind f :=
  (modelEquiv X f).symm ⟨F, h⟩

@[simp]
theorem indEval_mk (F : G → X) (h : ∀ a g, F (f a * g) = X.ρ a (F g)) (g : G) :
    X.indEval f g (indMk F h) = F g :=
  congrArg (fun y => y.val g) ((modelEquiv X f).apply_symm_apply ⟨F, h⟩)

end
end

end OAI.NumberTheory.Langlands.FRep
