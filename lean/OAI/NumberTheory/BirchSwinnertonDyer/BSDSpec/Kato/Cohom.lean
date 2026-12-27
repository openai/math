module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.PowerSeries.PiTopology

/-!
# Cyclotomic main conjecture: determinants via relative cohomology
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato
open Nat (Primes)
open scoped ComplexConjugate PowerSeries.WithPiTopology

scoped instance fact_prime (p : Primes) : Fact p.1.Prime := ⟨p.2⟩

abbrev Galois (K : Type) [Field K] := Gal(AlgebraicClosure K/K)
abbrev Γ := Galois ℚ
abbrev Λ (p : Primes) := PowerSeries ℤ_[p]

def Inertia (q : Primes) (g : Galois ℚ_[q]) : Prop :=
  ∀ x, spectralNorm ℚ_[q] _ x ≤ 1 → spectralNorm ℚ_[q] _ (g x - x) < 1

/-- Chosen places, complex conjugation and maps of decomposition groups. -/
structure Places where
  ιInf : AlgebraicClosure ℚ →+* ℂ
  c : Γ
  conjugation (x) : ιInf (c x) = conj (ιInf x)
  ι (q : Primes) : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ_[q]
  loc (q : Primes) : Galois ℚ_[q] →ₜ* Γ
  restriction (q g x) : ι q (loc q g x) = g (ι q x)

section Cocycles
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
  [TopologicalSpace M] (σ : G → M → M)

def IsCrossed (z : G → M) : Prop :=
  Continuous z ∧ ∀ g h, z (g*h) = z g + σ g (z h)

/-- Ordinary group-cochain differential (inhomogeneous). -/
def δ {n : ℕ} (f : C(Fin n → G, M)) (x : Fin (n+1) → G) : M :=
  σ (x 0) (f (x ∘ Fin.succ)) +
  ∑ j : Fin (n+1), (-1 : ℤ) ^ (j.val+1) • f (Fin.contractNth j (·*·) x)

/-- Fiber of restriction, cycles in degree n+1. -/
def PlusCycle {H : Type} [Group H] [TopologicalSpace H] (i : H → G) {n : ℕ}
    (w : C(Fin (n+1) → G, M) × C(Fin n → H, M)) : Prop :=
  (∀ x, δ σ w.1 x = 0) ∧ ∀ x, w.1 (i ∘ x) = δ (σ ∘ i) w.2 x

/-- Fiber of restriction, boundaries in degree n+2. -/
def PlusBoundary {H : Type} [Group H] [TopologicalSpace H] (i : H → G) {n : ℕ}
    (w : C(Fin (n+2) → G, M) × C(Fin (n+1) → H, M)) : Prop :=
  ∃ f z, (∀ x, w.1 x = δ σ f x) ∧ ∀ x, w.2 x = f (i ∘ x) - δ (σ ∘ i) z x

end Cocycles

/-- Presentation of the module of cycles (`good`) modulo boundaries (`bad`).
We use this existentially so no proofs are needed to state lengths etc. -/
structure Presentation (R : Type) [CommRing R] {A : Type} [AddCommGroup A] [Module R A]
    (good bad : A → Prop) where
  Z : Submodule R A
  mem_Z (z) : z ∈ Z ↔ good z
  H : Type
  [add : AddCommGroup H]
  [moduleH : Module R H]
  classOf : Z →ₗ[R] H
  onto : Function.Surjective classOf
  kernel (z) : classOf z = 0 ↔ bad z.val

attribute [instance] Presentation.add Presentation.moduleH

/-- Presentation of Gₛ, quotient killing inertia outside S, including
the archimedean restriction. -/
structure Global (P : Places) (S : Finset Primes) where
  G : Type
  [grp : Group G]
  [top : TopologicalSpace G]
  π : Γ →ₜ* G
  quotient : Topology.IsQuotientMap π
  ker : π.ker = (Subgroup.normalClosure
    (⋃ q, ⋃ (_ : q ∉ S), P.loc q '' {g | Inertia q g})).topologicalClosure
  arch : Galois ℝ →ₜ* G
  arch_apply (g) : g ≠ 1 → arch g = π P.c

attribute [instance] Global.grp Global.top

variable {P : Places} {S : Finset Primes} {p : Primes}
    {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped Matrix

def Twist {R : Type} [CommRing R] [Algebra ℤ_[p] R]
    (ρ : Γ →* Matrix ι ι ℤ_[p]) (χ : Γ → R) (g : Γ) : Matrix ι ι R :=
  χ g • (ρ g).map (algebraMap ℤ_[p] R)

/-- Real boundary (for an invariant vector). -/
def realBoundary (σ : Γ → Matrix ι ι (Λ p)) (y : ι → ℤ) (g : Γ) : ι → Λ p :=
  σ g *ᵥ (fun i => (y i : Λ p)) - (fun i => (y i : Λ p))

/-- Descent to Gₛ. -/
structure Descent (D : Global P S) (σ : Γ → Matrix ι ι (Λ p)) where
  act : D.G → (ι → Λ p) → ι → Λ p
  formula (g x) : act (D.π g) x = σ g *ᵥ x
  continuous : Continuous (Function.uncurry act)

def locLength {R : Type} [CommRing R] (v : Ideal R) [v.IsPrime]
    (N : Type) [AddCommGroup N] [Module R N] : ℕ∞ :=
  Module.length (Localization v.primeCompl) (LocalizedModule v.primeCompl N)

section Determinant
variable {D : Global P S} {σ : Γ → Matrix ι ι (Λ p)}

/-- Generation of the inverse determinant by (Y ∧ Z)/b (b ≠ 0).
We exhibit a two-term free model of the fiber, with quasi-isomorphism.
X : columns of cycles mapping to Y,Z (second coordinates zero);
T : extra columns to give generic basis. -/
def Generates (d : Descent D σ) (Y Z : Γ → ι → Λ p) (b : Λ p) : Prop :=
  ∃ (J K : Type) (_ : Fintype J) (_ : Fintype K) (_ : DecidableEq K)
    (e : Fin 2 ⊕ K ≃ J) (A : Matrix K J (Λ p))
    (f : (J → Λ p) →ₗ[Λ p] C(Fin 1 → D.G, ι → Λ p))
    (g : (K → Λ p) →ₗ[Λ p] C(Fin 2 → D.G, ι → Λ p) × C(Fin 1 → Galois ℝ, ι → Λ p)),
    -- Cochain map: in degree 1 (f,0), degree 2 g
    (∀ a x, δ d.act (f a) x = (g (A *ᵥ a)).1 x) ∧
    (∀ a x, f a (D.arch ∘ x) = (g (A *ᵥ a)).2 x) ∧
    (∀ t, PlusCycle d.act D.arch (g t)) ∧
    -- Quasi-isomorphism
    (∀ z, IsCrossed d.act z → z (D.π P.c) = 0 →
      ∃! a, A *ᵥ a = 0 ∧ ∀ x, f a (fun _ => x) = z x) ∧
    (∀ w, PlusCycle d.act D.arch w → ∃ t, PlusBoundary d.act D.arch (w - g t)) ∧
    (∀ t, PlusBoundary d.act D.arch (g t) → ∃ a, A *ᵥ a = t) ∧
    (∀ n w, PlusCycle d.act D.arch (n := n+2) w → PlusBoundary d.act D.arch w) ∧
    -- Generator
    ∃ (X : Matrix J (Fin 2) (Λ p)) (T : Matrix J K (Λ p)),
      A * X = 0 ∧ (∀ x, f (X.col 0) (fun _ => D.π x) = Y x) ∧
      (∀ x, f (X.col 1) (fun _ => D.π x) = Z x) ∧
      (A * T).det ≠ 0 ∧
      Associated (((X.fromCols T).submatrix e id).det) (b * (A * T).det)

end Determinant

/-- Denominator b, twist χ, parity vector y, zeta cocycle z, Euler support correction. -/
def Determinant (P : Places) (S : Finset Primes) (ρ : Γ →* Matrix ι ι ℤ_[p])
    (χ : Γ → Λ p) (y : ι → ℤ) (b : ℤ_[p])
    (z : Γ → ι → Λ p) (euler : Λ p) : Prop :=
  let σ := Twist ρ χ
  ∃ (D : Global P S) (d : Descent D σ),
    Generates d (realBoundary σ y) (euler • z) (algebraMap ℤ_[p] _ b)

/-- Containment and length equality for an inclusion of cohomology modules.
C is the companion H² module. -/
def Contains {R X Y V : Type} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (i : X →ₗ[R] Y) (b : R) (z : V → Y)
    (C : Type) [AddCommGroup C] [Module R C] : Prop :=
  Nonempty (X ≃ₗ[R] R) ∧ Module.length R C ≠ ⊤ ∧
    ∃ w : V → X, (∀ v x, b • i x = z v ↔ x = w v) ∧
      Module.length R (X ⧸ Submodule.span R (Set.range w)) = Module.length R C

def Located {R X Y V : Type} [CommRing R] [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (i : X →ₗ[R] Y) (b : R) (z : V → Y)
    (C : Type) [AddCommGroup C] [Module R C] : Prop :=
  ∀ (v : Ideal R) [v.IsPrime], v.height = 1 → (2 : R) ∉ v →
    Contains (LocalizedModule.map v.primeCompl i) (algebraMap R _ b)
      (fun x => LocalizedModule.mk (z x) 1)
      (LocalizedModule v.primeCompl C)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato
