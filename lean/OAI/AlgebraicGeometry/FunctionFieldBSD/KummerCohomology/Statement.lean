module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Chern
public import OAI.NumberTheory.Transcendence.Geo.Along.Ops
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Tate for divisors — statements

* `SurfaceDivisor`: finite-field surface theorem (we allow dimension ≤2)

See `Chern` for the cycle class (first Chern) convention. Tensor products
are written with scalar factor first (canonical symmetry).
`SchFT k` is separated finite type over k. We make no geometric
connectedness assumptions. `Geo` allows any choice of base change.
For instance use `c = Y.cart (Sp.map (algebraMap k Ω))`.
We work with small schemes (`Scheme.{0}`).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

open scoped TensorProduct

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

/-- A cartesian square exhibiting X as Y base-changed to Ω. -/
abbrev Geo (Y : SchFT k) (X : SchFT Ω) :=
  SFT.Cart (Sp.map (algebraMap k Ω)) X Y

section

variable {Y : SchFT k} {X : SchFT Ω}

/-- Geometric Frobenius, the inverse of x ↦ x^q. -/
def geometric (k Ω : Type) [Field k] [Field Ω] [Finite k] [Algebra k Ω]
    [Algebra.IsAlgebraic k Ω] : Gal(Ω/k) :=
  letI := Fintype.ofFinite k
  (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω)⁻¹

/-- id × Spec(σ). The map along which we pull back to compute Galois action. -/
def galMap (c : Geo Y X) (σ : Gal(Ω/k)) : X.X ⟶ X.X :=
  (c.act (Sp.map (σ : Ω →+* Ω)) (by
    rw [← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext (σ.commutes)))).hom

lemma galMap_fst (c : Geo Y X) (σ : Gal(Ω/k)) : galMap c σ ≫ c.hom = c.hom :=
  c.act_hom _ _

lemma galMap_snd (c : Geo Y X) (σ : Gal(Ω/k)) :
    galMap c σ ≫ X.π = X.π ≫ Sp.map (σ : Ω →+* Ω) :=
  (c.act _ _).over

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Invariants for the specified Galois elements. -/
def invQ (c : Geo Y X) (S : Set Gal(Ω/k)) : Submodule ℚ_[ℓ] (HQ ℓ X.X 2) where
  carrier := {x | ∀ σ ∈ S, pullQ ℓ 2 (galMap c σ) x = x}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy σ h := by rw [map_add, hx σ h, hy σ h]
  smul_mem' r _ hx σ h := by rw [map_smul, hx σ h]

lemma mem_invQ_of_pull (c : Geo Y X) (S : Set Gal(Ω/k)) (x : HQ ℓ Y.X 2) :
    pullQ ℓ 2 c.hom x ∈ invQ ℓ c S := by
  intro σ _
  rw [← pullQ_comp_apply, galMap_fst]

/-- Divisor cycle class on Y landing in geometric invariants. -/
def cycleQ (c : Geo Y X) (h : (ℓ : k) ≠ 0) (S : Set Gal(Ω/k)) :
    ℚ_[ℓ] ⊗[ℤ] Y.X.Pic →ₗ[ℚ_[ℓ]] invQ ℓ c S :=
  (pullQ ℓ 2 c.hom).codRestrict _ (mem_invQ_of_pull ℓ c S) ∘ₗ
    LinearMap.liftBaseChange ℚ_[ℓ] (c1Q (.of_field Y.π h)).toIntLinearMap


/-- Invariants for the specified Galois elements. -/
def invZ (c : Geo Y X) (S : Set Gal(Ω/k)) : Submodule ℤ_[ℓ] (HZ ℓ X.X 2) where
  carrier := {x | ∀ σ ∈ S, pullZ ℓ 2 (galMap c σ) x = x}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy σ h := by rw [map_add, hx σ h, hy σ h]
  smul_mem' r _ hx σ h := by rw [map_smul, hx σ h]

lemma mem_invZ_of_pull (c : Geo Y X) (S : Set Gal(Ω/k)) (x : HZ ℓ Y.X 2) :
    pullZ ℓ 2 c.hom x ∈ invZ ℓ c S := by
  intro σ _
  rw [← pullZ_comp_apply, galMap_fst]

/-- Divisor cycle class on Y landing in geometric invariants. -/
def cycleZ (c : Geo Y X) (h : (ℓ : k) ≠ 0) (S : Set Gal(Ω/k)) :
    ℤ_[ℓ] ⊗[ℤ] Y.X.Pic →ₗ[ℤ_[ℓ]] invZ ℓ c S :=
  (pullZ ℓ 2 c.hom).codRestrict _ (mem_invZ_of_pull ℓ c S) ∘ₗ
    LinearMap.liftBaseChange ℤ_[ℓ] (c1Z (.of_field Y.π h)).toIntLinearMap

lemma cycleQ_tmul (c : Geo Y X) (h : (ℓ : k) ≠ 0) (S : Set Gal(Ω/k))
    (a : ℚ_[ℓ]) (d : Y.X.Pic) :
    (cycleQ ℓ c h S (a ⊗ₜ[ℤ] d)).val =
      a • pullQ ℓ 2 c.hom (c1Q (.of_field Y.π h) d) := by
  rw [cycleQ, LinearMap.comp_apply, LinearMap.liftBaseChange_tmul, map_smul]
  rfl

lemma cycleZ_tmul (c : Geo Y X) (h : (ℓ : k) ≠ 0) (S : Set Gal(Ω/k))
    (a : ℤ_[ℓ]) (d : Y.X.Pic) :
    (cycleZ ℓ c h S (a ⊗ₜ[ℤ] d)).val =
      a • pullZ ℓ 2 c.hom (c1Z (.of_field Y.π h) d) := by
  rw [cycleZ, LinearMap.comp_apply, LinearMap.liftBaseChange_tmul, map_smul]
  rfl

end

def SurfaceDivisor : Prop :=
  ∀ (k : Type) [Field k] [Finite k]
    (Y : SchFT k) [Smooth Y.π] [IsProjective Y.π] (_ : Order.krullDim Y.X ≤ 2)
    (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω] (X : SchFT Ω) (c : Geo Y X)
    (ℓ : ℕ) [Fact ℓ.Prime] (h : (ℓ : k) ≠ 0),
    Surjective (cycleQ ℓ c h {geometric k Ω})

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
