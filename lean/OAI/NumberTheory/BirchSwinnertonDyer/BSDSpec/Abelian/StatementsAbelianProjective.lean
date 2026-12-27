module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.StatementsAbelianEuler
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Specification: projectors and covariant Euler products

Complex endomorphism algebra, and specification of the Euler product
of the summand defined by an idempotent on first **homology**. Used
for the synthetic modulus formula.

Variables are classical as in [Euler](StatementsAbelianEuler.lean): though we're using homology, the
polynomials are scaled so the local inverse factor is obtained by
substitution of `q^(-s)`.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open CategoryTheory
open scoped TensorProduct

namespace Points

variable {R : Type} [CommRing R]

instance : Category (Points R) where
  Hom := Hom
  id _ := ⟨fun _ => .id _, fun _ _ _ => rfl⟩
  comp u v := ⟨fun f => (v.app f).comp (u.app f), fun i h x => by
    rw [AddMonoidHom.comp_apply, u.naturality, v.naturality]; rfl⟩

lemma hom_ext {X Y : Points R} {u v : X ⟶ Y}
    (h : ∀ {S : Type} [CommRing S] (f : R →+* S) x, u.app f x = v.app f x) : u = v := by
  cases u; cases v; congr; funext S _ f; ext x; exact h f x

@[instance_reducible] def homGroup (X Y : Points R) : AddCommGroup (X ⟶ Y) :=
  letI : Zero (X ⟶ Y) := ⟨⟨fun _ => 0, by intros; simp⟩⟩
  letI : Add (X ⟶ Y) := ⟨fun u v => ⟨fun f => u.app f + v.app f,
    by intros; simp [Hom.naturality]⟩⟩
  letI : Neg (X ⟶ Y) := ⟨fun u => ⟨fun f => -u.app f,
    by intros; simp [Hom.naturality]⟩⟩
  letI : Sub (X ⟶ Y) := ⟨fun u v => ⟨fun f => u.app f - v.app f,
    by intros; simp [Hom.naturality]⟩⟩
  letI : SMul ℕ (X ⟶ Y) := ⟨fun n u => ⟨fun f => n • u.app f,
    by intros; simp [Hom.naturality]⟩⟩
  letI : SMul ℤ (X ⟶ Y) := ⟨fun n u => ⟨fun f => n • u.app f,
    by intros; simp [Hom.naturality]⟩⟩
  Function.Injective.addCommGroup
    (fun u S _ f => u.app f : (X ⟶ Y) → ∀ (S : Type) [CommRing S] (f : R →+* S),
      X.pt f →+ Y.pt f)
    (by intro u v h; refine hom_ext ?_; intro S _ f x; exact congr($(h) S _ f x))
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance : Preadditive (Points R) where
  homGroup := homGroup
  add_comp _ _ _ u v w := hom_ext fun f x => (w.app f).map_add (u.app f x) (v.app f x)
  comp_add _ _ _ _ _ _ := rfl

/-- Prefer the ℤ-algebra structure from rings rather than the one from
ℤ-linear categories, to avoid a typeclass diamond for tensor products. -/
instance (priority := 1100) intEndAlgebra (A : Points R) :
    Algebra ℤ (End A) := Ring.toIntAlgebra _

/-- Endomorphism algebra with complex coefficients (composition product). -/
abbrev Coeff (A : Points R) := ℂ ⊗[ℤ] End A

/-- The linear action on points tensored with ℂ. -/
def action (A : Points R) {S : Type} [CommRing S] (f : R →+* S) :
    A.Coeff →ₗ[ℂ] Module.End ℂ (ℂ ⊗[ℤ] A.pt f) :=
  let ev : End A →+ Module.End ℤ (A.pt f) :=
    ⟨⟨fun u => ((u : A ⟶ A).app f).toIntLinearMap, rfl⟩, fun _ _ => rfl⟩
  ((LinearMap.baseChangeHom _ _ _ _).comp ev.toIntLinearMap).liftBaseChange ℂ

end Points

variable {K : Type} [Field K]

def projRank (A : Points K) (b : A.Coeff) : ℕ :=
  Module.finrank ℂ (LinearMap.range (A.action (algebraMap K K) b))

/-- `p` acts by pullback, extended linearly to the whole endomorphism
algebra with coefficients. -/
def H1.Pullback {A : Points K} {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
    (H : H1 A ℓ) (p : A.Coeff →ₗ[ℂ] Module.End ℂ H.V) : Prop :=
  ∀ f : End A, p (1 ⊗ₜ f) = H.pull f

/-- On the range of the endomorphism, we have an action by linear
maps intertwining with that on the full space via the inclusion. -/
def Restricted {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : G → Module.End ℂ V) {a : Module.End ℂ V}
    (r : Representation ℂ G (LinearMap.range a)) : Prop :=
  ∀ g x, (r g x : V) = ρ g x

variable [NumberField K]

open Polynomial in
/-- Euler product for first homology (dual of H¹) on a projector
summand. Polynomials in classical variable, so with q scaling. -/
def IsProj (A : Points K) (b : A.Coeff) (D : EulerProduct K) : Prop :=
  ∀ (v : FinitePrime K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ],
    ¬ ℓ.val ∣ q v → ∀ H : H1 A ℓ,
      ∃ p, H.Pullback p ∧
        ∃ r : Representation ℂ (Galois K) (LinearMap.range (p b).dualMap),
        ∃ P : Polynomial ℂ,
          Restricted H.ρ.dual r ∧ IsFactor v r P ∧
          D v = P.comp (C (q v : ℂ) * X)

/-- Well-definedness and convergence, including existence
of all the choices (by `EulerOk`). -/
def ProjectionOk (A : Points K) (b : A.Coeff) : Prop :=
  EulerOk A ∧ (∃! D, IsProj A b D) ∧ ∀ D, IsProj A b D → D.Converges

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
