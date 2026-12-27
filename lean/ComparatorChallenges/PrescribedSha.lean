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

@[instance_reducible]
def bc (A : Points R) (f : R →+* S) : Points S where
  pt g := A.pt (g.comp f)
  map i h := A.map i (by rw [← h]; rfl)

end Points

abbrev Galois (K : Type) [Field K] := Gal(AlgebraicClosure K/K)

abbrev Points.geom (A : Points K) := A.pts (AlgebraicClosure K)

def Points.act (A : Points K) (σ : Galois K) : A.geom →+ A.geom :=
  A.map σ.toAlgHom.toRingHom (RingHom.ext σ.commutes)

open NumberField

abbrev FinitePrime (K : Type) [Field K] [NumberField K] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 K)

scoped instance instFactPrimeValNat_oAI (ℓ : Nat.Primes) : Fact ℓ.val.Prime := ⟨ℓ.prop⟩

/-! ## Completions -/

section
variable [NumberField K]

/-- A completion at a finite place v. Norm extending the p-adic norm. -/
structure FiniteLocal (v : FinitePrime K) where
  F : Type
  [field : NontriviallyNormedField F]
  [ultra : IsUltrametricDist F]
  [alg : Algebra K F]
  p : Nat.Primes
  [padicAlg : NormedAlgebra ℚ_[p] F]
  [finite : FiniteDimensional ℚ_[p] F]
  dense : DenseRange (algebraMap K F)
  place (x : K) : ‖algebraMap K F x‖ ≤ 1 ↔ v.valuation K x ≤ 1

attribute [instance] FiniteLocal.field FiniteLocal.ultra FiniteLocal.alg FiniteLocal.padicAlg FiniteLocal.finite

/-- Completion (isomorphic to ℝ or ℂ) at an infinite place. -/
structure InfiniteLocal (v : InfinitePlace K) where
  F : Type
  [rc : RCLike F]
  [alg : Algebra K F]
  dense : DenseRange (algebraMap K F)
  place (x : K) : ‖algebraMap K F x‖ = v x

structure Completions (K : Type) [Field K] [NumberField K] where
  finite : ∀ v : FinitePrime K, FiniteLocal v
  infinite : ∀ v : InfinitePlace K, InfiniteLocal v

end

/-- Swap between finite and infinite places without duplication. -/
structure Local (K : Type) [Field K] where
  F : Type
  [field : NontriviallyNormedField F]
  [alg : Algebra K F]
  degree : ℕ

attribute [instance] Local.field Local.alg

section
variable [NumberField K]

abbrev PlaceIndex (K : Type) [Field K] [NumberField K] := FinitePrime K ⊕ InfinitePlace K

def FiniteLocal.degree {v : FinitePrime K} (M : FiniteLocal v) : ℕ :=
  Module.finrank ℚ_[M.p] M.F

def Completions.atPlace (C : Completions K) : PlaceIndex K → Local K
  | .inl v => ⟨(C.finite v).F, (C.finite v).degree⟩
  | .inr v =>
    letI := (C.infinite v).rc
    letI := (C.infinite v).alg
    ⟨(C.infinite v).F, Module.finrank ℝ (C.infinite v).F⟩

end

/-! ## Tate–Shafarevich -/

abbrev Points.over (A : Points K) (L : Type) [Field L] [Algebra K L] :=
  A.bc (algebraMap K L)

def Split (A : Points K) (z : Galois K → A.geom)
    (L : Type) [Field L] [Algebra K L] : Prop :=
  ∀ (i : AlgebraicClosure K →+* AlgebraicClosure L)
    (h : i.comp (algebraMap _ _) = (algebraMap L _).comp (algebraMap K L)),
    ∃ y : (A.over L).geom, ∀ (σ : Galois K) (τ : Galois L),
      (∀ a, i (σ a) = τ (i a)) → A.map i h (z σ) = (A.over L).act τ y - y

section
variable [NumberField K] (A : Points K) (C : Completions K)

structure LocallySplit (z : Galois K → A.geom) : Prop where
  continuous : IsLocallyConstant z
  cocycle (σ τ : Galois K) : z (σ * τ) = z σ + A.act σ (z τ)
  split (v : PlaceIndex K) : Split A z (C.atPlace v).F

end

/-- Every finite abelian p-group occurs as the full p-primary component
of the Tate–Shafarevich group of an abelian variety over ℚ.
The quotient Z/B is the group of everywhere locally trivial continuous
1-cocycles modulo coboundaries. -/
theorem prescribed_sha (p : Nat.Primes) (D : Type) [AddCommGroup D] [Finite D]
    (hD : ∃ n : ℕ, Nat.card D = p.val ^ n) :
    ∃ A : Points ℚ, A.IsAV ∧ Nonempty (Completions ℚ) ∧
      ∀ C : Completions ℚ, ∃ (Z : AddSubgroup (Galois ℚ → A.geom)) (B : AddSubgroup Z),
        (∀ z, z ∈ Z ↔ LocallySplit A C z) ∧
        (∀ z : Z, z ∈ B ↔ ∃ x : A.geom, ∀ σ, z.val σ = A.act σ x - x) ∧
        Nonempty (D ≃+ AddCommGroup.primaryComponent (Z ⧸ B) p.val) := by
  sorry

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian

end
end
