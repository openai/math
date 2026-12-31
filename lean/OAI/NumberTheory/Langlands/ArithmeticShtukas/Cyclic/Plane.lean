module

public import OAI.NumberTheory.Langlands.QuotientPoint
public import OAI.NumberTheory.Langlands.IsBCBasis
public import Mathlib.LinearAlgebra.StdBasis

/-!
# Coordinate planes as a functor of rings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

variable {n r : ℕ} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- Split rank-`r` quotients on the standard free module. -/
abbrev Plane (n r : ℕ) (R : Type) [CommRing R] :=
  QuotientPoint R (Fin n → R) r

namespace Plane

def extend (n : ℕ) (f : R →+* S) : (Fin n → R) →ₛₗ[f] (Fin n → S) where
  toFun v i := f (v i)
  map_add' _ _ := funext fun _ => map_add f _ _
  map_smul' _ _ := funext fun _ => map_mul f _ _

lemma isBC (n : ℕ) (f : R →+* S) : IsBC (extend n f) := by
  refine IsBC.of_basis (Pi.basisFun R _) (Pi.basisFun S _) fun i => ?_
  rw [Pi.basisFun_apply, Pi.basisFun_apply]
  funext j
  change f ((Pi.single i 1 : Fin n → R) j) = _
  by_cases e : j = i <;> simp [e]

def base (f : R →+* S) (x : Plane n r R) : Plane n r S :=
  x.map (isBC n f)

lemma base_id (x : Plane n r R) : base (.id _) x = x := x.map_id

lemma base_comp (g : S →+* T) (f : R →+* S) (x : Plane n r R) :
    base (g.comp f) x = base g (base f x) :=
  letI : RingHomCompTriple f g (g.comp f) := ⟨rfl⟩
  x.map_comp (isBC n g) (isBC n f)

end Plane

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M]

lemma same_map [Module S N] {f : R →+* S} {u v : M →ₛₗ[f] N}
    (hu : IsBC u) (hv : IsBC v) (e : ∀ x, u x = v x) (x : QuotientPoint R M r) :
    x.map hu = x.map hv := by
  cases LinearMap.ext e; rfl

variable [Module R N]

lemma inverse_qp (e : M ≃ₗ[R] N) (x : QuotientPoint R M r) :
    (x.map (.equiv e)).map (.equiv e.symm) = x := by
  rw [← QuotientPoint.map_comp]
  exact (same_map _ IsBC.id (fun _ => e.symm_apply_apply _) x).trans x.map_id

def equivQP (e : M ≃ₗ[R] N) : QuotientPoint R M r ≃ QuotientPoint R N r where
  toFun x := x.map (.equiv e)
  invFun x := x.map (.equiv e.symm)
  left_inv := inverse_qp _
  right_inv := inverse_qp e.symm

variable {M' N' : Type} [AddCommGroup M'] [AddCommGroup N'] [Module S M'] [Module S N']

lemma equivQP_commute (e : M ≃ₗ[R] N) (e' : M' ≃ₗ[S] N')
    {f : R →+* S} {u : M →ₛₗ[f] M'} {v : N →ₛₗ[f] N'}
    (hu : IsBC u) (hv : IsBC v) (h : ∀ x, e' (u x) = v (e x)) (x : QuotientPoint R M r) :
    equivQP e' (x.map hu) = (equivQP e x).map hv := by
  change QuotientPoint.map (IsBC.equiv e') _ = (x.map (.equiv e)).map hv
  rw [← QuotientPoint.map_comp, ← QuotientPoint.map_comp]
  exact same_map _ _ h x

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
