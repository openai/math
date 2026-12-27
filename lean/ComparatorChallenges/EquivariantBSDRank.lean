module

public import Mathlib

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

set_option autoImplicit false

-- Use the same category instance as the scheme definitions.
attribute [-instance] CategoryTheory.catToReflQuiver

/-! ### Abelian varieties -/

/-- Points of a commutative group scheme over a ring (as yet, just data). -/
structure Points (R : Type) [CommRing R] where
  pt {S : Type} [CommRing S] : (R →+* S) → Type
  [group {S : Type} [CommRing S] (f : R →+* S) : AddCommGroup (pt f)]
  map {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T} :
    (i : S →+* T) → i.comp f = g → pt f →+ pt g

attribute [instance] Points.group

variable {R S : Type} [CommRing R] [CommRing S] {K : Type} [Field K]

namespace Points

abbrev pts (A : Points R) (S : Type) [CommRing S] [Algebra R S] := A.pt (algebraMap R S)

open AlgebraicGeometry CategoryTheory

abbrev affine (f : R →+* S) : Over (Spec (.of R)) :=
  Over.mk (Spec.map (CommRingCat.ofHom f))

/-- Representation by a scheme. In particular ensures functoriality.
Schemes here and algebras of points are in universe 0. -/
structure Model (A : Points R) where
  obj : Over (Spec (.of R))
  equiv {S : Type} [CommRing S] (f : R →+* S) : A.pt f ≃ (affine f ⟶ obj)
  naturality {S T : Type} [CommRing S] [CommRing T] {f : R →+* S} {g : R →+* T}
      (i : S →+* T) (h : i.comp f = g) (x : A.pt f) :
    (equiv g (A.map i h x)).left = Spec.map (CommRingCat.ofHom i) ≫ (equiv f x).left

/-- An abelian variety: a proper smooth geometrically integral
commutative group scheme over a field. -/
def IsAV (A : Points K) : Prop :=
  ∃ m : A.Model, IsProper m.obj.hom ∧ Smooth m.obj.hom ∧ GeometricallyIntegral m.obj.hom

end Points

abbrev Galois (K : Type) [Field K] := Gal(AlgebraicClosure K/K)

abbrev Points.geom (A : Points K) := A.pts (AlgebraicClosure K)

def Points.act (A : Points K) (σ : Galois K) : A.geom →+ A.geom :=
  A.map σ.toAlgHom.toRingHom (RingHom.ext σ.commutes)

/-! ### Inverse local factors -/

open NumberField

abbrev FinitePrime (K : Type) [Field K] [NumberField K] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 K)
abbrev EulerProduct (K : Type) [Field K] [NumberField K] := FinitePrime K → Polynomial ℂ

section
variable [NumberField K]

def q (v : FinitePrime K) : ℕ := v.asIdeal.absNorm

/-- A place of the algebraic closure above v, via its normalized absolute value. -/
structure Prolong (v : FinitePrime K) where
  abs : AbsoluteValue (AlgebraicClosure K) ℝ
  nonarch : IsNonarchimedean abs
  above (x : K) : abs (algebraMap _ _ x) ≤ 1 ↔ (v.valuation K) x ≤ 1
  normalization : ∀ p : Nat.Primes, p.val ∣ q v → abs p.val = (p.val : ℝ)⁻¹

namespace Prolong
variable {v : FinitePrime K} (w : Prolong v)

def Decomposition (σ : Galois K) : Prop := ∀ x, w.abs (σ x) = w.abs x

def Inertia (σ : Galois K) : Prop :=
  w.Decomposition σ ∧ ∀ x, w.abs x ≤ 1 → w.abs (σ x - x) < 1

/-- A lift of arithmetic Frobenius. -/
def Arithmetic (σ : Galois K) : Prop :=
  w.Decomposition σ ∧ ∀ x, w.abs x ≤ 1 → w.abs (σ x - x ^ q v) < 1

end Prolong

-- Use the same domain, principal ideal and torsion-free instances as in the solution.
attribute [-instance] IsPrincipalIdealRing.of_isSimpleRing IsDomain.of_isSimpleRing
  Module.Flat.isTorsionFree in
/-- D = det(1 - X · Fr_geom | V^{inertia}) for any choices. -/
def IsFactor (v : FinitePrime K)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Galois K → Module.End ℂ V) (D : Polynomial ℂ) : Prop :=
  ∃ _ : FiniteDimensional ℂ V,
  ∀ (w : Prolong v) (φ : Galois K), w.Arithmetic φ →
    ∃ (W : Submodule ℂ V) (f : Module.End ℂ W),
      (∀ x, x ∈ W ↔ ∀ σ, w.Inertia σ → ρ σ x = x) ∧
      (∀ x : W, (f x : V) = ρ (φ⁻¹) x) ∧
      D = f.charpoly.reverse

namespace EulerProduct
variable (D : EulerProduct K)

def factor (v : FinitePrime K) (s : ℂ) : ℂ := ((D v).eval ((q v : ℂ) ^ (-s)))⁻¹

end EulerProduct
end

/-! ### H¹ -/

def tate (A : Points K) (ℓ : Nat.Primes) : AddSubgroup (ℕ → A.geom) where
  carrier := {x | x 0 = 0 ∧ ∀ n, ℓ.val • x (n+1) = x n}
  zero_mem' := ⟨rfl, fun _ => smul_zero _⟩
  add_mem' := by
    rintro x y ⟨h,h'⟩ ⟨g,g'⟩
    exact ⟨by simp [h,g], fun n => by simp [smul_add, h', g']⟩
  neg_mem' := by
    rintro x ⟨h,h'⟩
    exact ⟨by simp [h], fun n => by simp [h']⟩

variable {A : Points K} {ℓ : Nat.Primes}

def onTate (u : A.geom →+ A.geom) (x : tate A ℓ) : tate A ℓ :=
  ⟨fun n => u (x.val n), by
    obtain ⟨x, h, h'⟩ := x
    exact ⟨by simp [h], fun n => by rw [← map_nsmul]; simp [h']⟩⟩

scoped instance instFactPrimeValNat_oAI (ℓ : Nat.Primes) : Fact ℓ.val.Prime := ⟨ℓ.prop⟩

/-- ℤℓ-linearity condition, using the explicit scalar action on sequences. -/
def IsLinear [Algebra ℚ_[ℓ] ℂ] (f : tate A ℓ →+ ℂ) : Prop :=
  ∀ (a : ℤ_[ℓ]) (x y : tate A ℓ),
    (∀ n, y.val n = (a.toZModPow n).val • x.val n) →
      f y = algebraMap ℚ_[ℓ] ℂ a * f x

/-- Model of H¹(A) = Hom_{ℤℓ}(Tℓ(A), ℂ), with its Galois action. -/
structure TateDual (A : Points K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] where
  V : Type
  [add : AddCommGroup V]
  [moduleC : Module ℂ V]
  [fin : FiniteDimensional ℂ V]
  ρ : Representation ℂ (Galois K) V
  pair : V →ₗ[ℂ] (tate A ℓ →+ ℂ)
  linear (v : V) : IsLinear (pair v)
  perfect (f) : IsLinear f → ∃! v, pair v = f
  galois (σ v x) : pair (ρ σ v) x = pair v (onTate (A.act σ⁻¹) x)

attribute [instance] TateDual.add TateDual.moduleC TateDual.fin

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

end
end

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P7

open Abelian
open scoped TensorProduct

variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module ℂ V]

/-- Euler product of a twist: tensor with the representation
**before** taking inertia invariants. -/
def IsArtinTwist (A : Points K) (τ : Representation ℂ (Galois K) V) (D : EulerProduct K) : Prop :=
  ∀ (v : FinitePrime K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ],
    ¬ ℓ.val ∣ q v → ∀ H : TateDual A ℓ, IsFactor v (H.ρ.tprod τ) (D v)

/-- Equivariant BSD rank formula for the Artin twist by τ. The representation ρ is
the natural action on the complexified Mordell–Weil group. -/
theorem equivariant_bsd_rank {F : Type} [Field F] [NumberField F] [Algebra K F] [IsGalois K F]
    (A : Points K) (hA : A.IsAV) [FiniteDimensional ℂ V] (τ : Representation ℂ Gal(F/K) V) :
    ∃ ρ : Representation ℂ Gal(F/K) (ℂ ⊗[ℤ] A.pts F),
      (∀ g, ρ g = (A.map g.toAlgHom.toRingHom g.toAlgHom.comp_algebraMap).toIntLinearMap.baseChange ℂ) ∧
      ∀ π : Galois K →* Gal(F/K), (∃ i : F →ₐ[K] AlgebraicClosure K, ∀ σ x, σ (i x) = i (π σ x)) →
        (∃! D, IsArtinTwist A (τ.comp π) D) ∧
        ∀ D, IsArtinTwist A (τ.comp π) D →
          ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L {s | 1 < s.re ∨ s = 1} ∧
            (∀ s : ℂ, 3 / 2 < s.re → HasProd (fun v => D.factor v s) (L s)) ∧
            analyticOrderAt L 1 = Module.finrank ℂ (τ.IntertwiningMap ρ) := by
  sorry

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.P7

end
