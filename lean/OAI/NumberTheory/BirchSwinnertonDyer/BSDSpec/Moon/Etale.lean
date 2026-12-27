module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Etale.Etale
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho

/-!
# Specification: ℓ-adic cohomology

Conventions and code follow `OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Etale`, here in all degrees.
Big étale site. See `Computes` below.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon

open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct

variable {X Y : Scheme.{0}} {K : Type} [Field K]

namespace Coh

open BSDSpec.Abelian.Etale (coeff free red base)
open scoped BSDSpec.Abelian.Etale

/-- H^w(X,ℤ/m). -/
def FinH (X : Scheme.{0}) (w m : ℕ) : Type 1 :=
  Abelian.Ext (free.obj X) (coeff m) w

instance (X : Scheme.{0}) (w m : ℕ) : AddCommGroup (FinH X w m) :=
  inferInstanceAs (AddCommGroup (Abelian.Ext.{1} (free.obj X) (coeff m) w))

variable {w : ℕ}

/-- Pullback in cohomology. -/
def pre (m : ℕ) (f : X ⟶ Y) : FinH Y w m →+ FinH X w m :=
  (Abelian.Ext.mk₀ (free.map f)).precomp _ (zero_add w)

/-- Reduction of coefficients in cohomology. -/
def reduce {m n : ℕ} (h : m ∣ n) : FinH X w n →+ FinH X w m :=
  (Abelian.Ext.mk₀ (red h)).postcomp _ (add_zero w)

/-- H^w(X,ℤℓ): compatible sequences. -/
def H (X : Scheme.{0}) (w : ℕ) (ℓ : Nat.Primes) :
    AddSubgroup ((n : ℕ) → FinH X w (ℓ.1 ^ n)) where
  carrier := {x | ∀ n, reduce (pow_dvd_pow ℓ.1 n.le_succ) (x (n + 1)) = x n}
  zero_mem' _ := map_zero _
  add_mem' hx hy n := by rw [Pi.add_apply, map_add, hx, hy, Pi.add_apply]
  neg_mem' hx n := by rw [Pi.neg_apply, map_neg, hx, Pi.neg_apply]

def pull {ℓ : Nat.Primes} (f : X ⟶ Y) : H Y w ℓ →+ H X w ℓ where
  toFun x := ⟨fun n => pre _ f (x.val n), fun n => by
    dsimp only
    rw [← x.property n]
    exact Abelian.Ext.comp_assoc_of_third_deg_zero (Abelian.Ext.mk₀ (free.map f)) (x.val (n+1))
      (Abelian.Ext.mk₀ (red _)) (zero_add _)⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)

/-- X over the algebraic closure. -/
abbrev geo (f : X ⟶ Spec (.of K)) := pullback f (base K)

/-- Acting via the base. -/
def galois (f : X ⟶ Spec (.of K)) (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    geo f ⟶ geo f :=
  pullback.map _ _ _ _ (𝟙 _) (Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom)) (𝟙 _)
    (by simp) (by
      rw [Category.comp_id, base, ← Spec.map_comp]
      congr 1
      ext a
      exact (σ.commutes a).symm)

end Coh

open Coh
open scoped BSDSpec.Abelian

/-- `V` gives geometric étale cohomology after scalar extension, compatibly with
Galois action. The ℤℓ-action on H is specified coordinatewise via residues. -/
def Computes (f : X ⟶ Spec (.of K)) (w : ℕ) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    (V : Trace.Rho (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) : Prop :=
  letI := Algebra.compHom ℂ (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  ∃ _ : Module ℤ_[ℓ] (H (geo f) w ℓ),
    (∀ (a : ℤ_[ℓ]) (x : H (geo f) w ℓ) (n : ℕ),
      (a • x).val n = (a.toZModPow n).val • x.val n) ∧
    ∃ e : ℂ ⊗[ℤ_[ℓ]] (H (geo f) w ℓ) ≃ₗ[ℂ] V,
      ∀ σ x, e (1 ⊗ₜ pull (galois f σ) x) = V.ρ σ (e (1 ⊗ₜ x))

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon
