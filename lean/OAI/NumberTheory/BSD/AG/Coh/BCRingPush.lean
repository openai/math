module
public import OAI.NumberTheory.BSD.AG.Space.RingPush
public import OAI.NumberTheory.BSD.AG.QC.BC
import OAI.NumberTheory.BSD.AG.Coh.BC

/-!
# Base change across a pushout
-/

namespace OAI.NumberTheory.BSD.AG
open TensorProduct Function

variable {R S A B M N : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [AddCommGroup M] [AddCommGroup N]
  [Algebra R A] [Module A M] [Module R M] [IsScalarTower R A M]
  [Algebra S B] [Module B N] [Module S N] [IsScalarTower S B N]

private theorem aux [Algebra R S] [Algebra A B] [Algebra R B]
    [IsScalarTower R S B] [IsScalarTower R A B] [Algebra.IsPushout R S A B]
    (f : M →ₛₗ[algebraMap A B] N) (g : M →ₛₗ[algebraMap R S] N)
    (e : ∀ x, f x = g x) : BC f ↔ BC g := by
  rw [BC.iff_inflate, BC.iff_inflate]
  let c := Algebra.IsPushout.cancelBaseChange R S A B M
  have h : BC.inflate f ∘ c.symm = BC.inflate g := by
    ext t
    induction t with
    | add _ _ ih jh => simp only [comp_apply, map_add] at *; rw [ih, jh]
    | tmul _ _ =>
      simp only [c, comp_apply, Algebra.IsPushout.cancelBaseChange_symm_tmul,
        BC.inflate_tmul, IsScalarTower.algebraMap_smul, e]
  rw [← h, c.symm.bijective.of_comp_iff]

public theorem RingPush.bc_restrict_iff {σ : R →+* S} {τ : A →+* B}
    (h : RingPush (algebraMap R A) σ τ (algebraMap S B))
    (f : M →ₛₗ[τ] N) (g : M →ₛₗ[σ] N)
    (e : ∀ x, f x = g x) : BC f ↔ BC g := by
  let := σ.toAlgebra
  let := τ.toAlgebra
  let := (τ.comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq' h.comm
  have : Algebra.IsPushout R S A B := iff_isPushout.mp h.flip
  exact aux (A := A) (S := S) (R := R) (B := B) f g e

end OAI.NumberTheory.BSD.AG
