module

public import OAI.NumberTheory.Langlands.AG.QC.Basic

/-!
# Isomorphisms from pointwise equivalences
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

namespace QC

variable {k : Type} [CommRing k] {X : Space k} {M N : QC X}

section

variable
  (e : ∀ {A} (x : X A), M.obj x ≃ₗ[A] N.obj x)
  (h : ∀ {A B} {x : X A} {y : X B} (φ : A ⟶ B) (g : X.map φ x = y) (m : M.obj x),
    e y (M.map φ g m) = N.map φ g (e x m))

include h

/-- Isomorphism from pointwise linear equivalences. -/
def isoOfEquiv : M ≅ N where
  hom := Hom.mk' (fun x => (e x).toLinearMap) h
  inv := Hom.mk' (fun x => (e x).symm.toLinearMap) (by
    intro A B x y φ g m
    apply (e y).injective
    simp [h])
  hom_inv_id := hom_ext fun _ x m => (e x).symm_apply_apply m
  inv_hom_id := hom_ext fun _ x m => (e x).apply_symm_apply m

@[simp] lemma isoOfEquiv_hom_app {A} (x : X A) (m : M.obj x) :
    (isoOfEquiv e h).hom.app x m = e x m := rfl

@[simp] lemma isoOfEquiv_inv_app {A} (x : X A) (m : N.obj x) :
    (isoOfEquiv e h).inv.app x m = (e x).symm m := rfl

end

variable {A : CommAlgCat.{0} k}

/-- Component of an isomorphism as a linear equivalence. -/
def appEquiv (e : M ≅ N) (x : X A) : M.obj x ≃ₗ[A] N.obj x :=
  { e.hom.appL x with
    invFun := e.inv.app x
    left_inv := inv_hom_app e x
    right_inv := hom_inv_app e x }

@[simp↓] lemma appEquiv_apply (e : M ≅ N) (x : X A) (m : M.obj x) :
    appEquiv e x m = e.hom.app x m := rfl

@[simp↓] lemma appEquiv_symm_apply (e : M ≅ N) (x : X A) (m : N.obj x) :
    (appEquiv e x).symm m = e.inv.app x m := rfl

lemma Hom.app_bijective (f : M ⟶ N) [IsIso f] (x : X A) :
    Function.Bijective (f.app x) :=
  (appEquiv (asIso f) x).bijective

lemma isIso_of_app_bijective (f : M ⟶ N)
    (h : ∀ ⦃A⦄ (x : X A), Function.Bijective (f.app x)) : IsIso f := by
  let e := isoOfEquiv (fun x => LinearEquiv.ofBijective (f.appL x) (h x))
    (fun φ g m => f.naturality φ g m)
  exact inferInstanceAs (IsIso e.hom)

end QC

end OAI.NumberTheory.Langlands.AG
