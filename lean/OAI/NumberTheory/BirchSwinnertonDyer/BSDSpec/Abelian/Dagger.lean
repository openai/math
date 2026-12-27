module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.BiLine
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Independence

/-!
# Complex Hom and dagger

For abelian varieties over number fields, dagger denotes the Rosati
operator of any polarization defined over the ground field, acting
on geometric endomorphisms (extended **linearly** over ℂ).

The moment statements give existence, involutivity, descent to
ground-field endomorphisms, and independence of the resulting characters.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

open CategoryTheory
open scoped TensorProduct

variable {K : Type} [Field K]

namespace Points

variable (A B : Points K)

def homDim : ℕ := Module.finrank ℤ (A ⟶ B)

/-- As `A.Coeff` when B = A. -/
abbrev HomC := ℂ ⊗[ℤ] (A ⟶ B)

/-- Composition, in diagram order. -/
def compC {A B C : Points K} :
    A.HomC B →ₗ[ℂ] B.HomC C →ₗ[ℂ] A.HomC C :=
  ((LinearMap.baseChangeHom ℤ ℂ _ _).comp (Linear.comp A B C)).liftBaseChange ℂ

/-- u ↦ f ◦ u ◦ e. -/
def cornerMap (e : A.Coeff) (f : B.Coeff) : Module.End ℂ (A.HomC B) :=
  (compC.flip f) ∘ₗ (compC e)

/-- Dimension of the Hom corner; for projector summands. -/
def corner (e : A.Coeff) (f : B.Coeff) : ℕ :=
  Module.finrank ℂ (LinearMap.range (A.cornerMap B e f))

abbrev GeomHom :=
  (A.over (AlgebraicClosure K)).HomC (B.over (AlgebraicClosure K))

def geometricC : A.HomC B →ₗ[ℂ] A.GeomHom B :=
  let b : (A ⟶ B) →+ A.HomOver B (AlgebraicClosure K) :=
    ⟨⟨fun f => f.bc _, rfl⟩, fun _ _ => rfl⟩
  b.toIntLinearMap.baseChange ℂ

def galC (σ : Galois K) : Module.End ℂ (A.GeomHom B) :=
  have bc_zero {S : Type} [CommRing S] {u v : K →+* S}
      (i : S →+* S) (h : i.comp u = v) :
      (0 : A.bc u ⟶ B.bc u).bcMap i h = 0 := by subst v; rfl
  have bc_add {S : Type} [CommRing S] {u v : K →+* S}
      (i : S →+* S) (h : i.comp u = v) (f g : A.bc u ⟶ B.bc u) :
      (f + g).bcMap i h = f.bcMap i h + g.bcMap i h := by subst v; rfl
  let g : A.HomOver B (AlgebraicClosure K) →+ A.HomOver B (AlgebraicClosure K) :=
    ⟨⟨fun f => f.gal σ, bc_zero ..⟩, bc_add _ _⟩
  g.toIntLinearMap.baseChange ℂ

end Points

/-- Rosati relation relative to a polarization u with target the dual.
For each integral endomorphism f, some dual g has g ∘ u = u ∘ d(f).
Here d is taken complex-linear, so this determines d everywhere. -/
def BiLine.IsRosati {A B : Points K} (P : BiLine A B) (u : A ⟶ B)
    (d : Module.End ℂ (A.HomC A)) : Prop :=
  ∀ f : A ⟶ A, ∃ g : B ⟶ B, P.IsAdjoint P f g ∧
    Points.compC (d (1 ⊗ₜ f)) (1 ⊗ₜ u) = 1 ⊗ₜ (u ≫ g)

namespace Points

variable (A : Points K)

/-- Rosati for some polarization defined over the ground field,
acting on geometric endomorphisms. -/
def IsDagger (δ : Module.End ℂ (A.GeomHom A)) : Prop :=
  let i := algebraMap K (AlgebraicClosure K)
  ∃ (B : Points K) (P : BiLine A B) (u : A ⟶ B),
    B.IsAV ∧ P.IsDuality ∧ P.IsPolarization u ∧
    (P.bc i).IsRosati (u.bc i) δ

def Descends (δ : Module.End ℂ (A.GeomHom A)) (d : Module.End ℂ (A.HomC A)) : Prop :=
  ∀ u, A.geometricC A (d u) = δ (A.geometricC A u)

/-- Trace of dagger on **ground** endomorphisms. -/
def tau : ℤ :=
  Classical.epsilon fun n => ∃ δ d, A.IsDagger δ ∧ A.Descends δ d ∧
    LinearMap.trace ℂ _ d = (n : ℂ)

end Points
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian
