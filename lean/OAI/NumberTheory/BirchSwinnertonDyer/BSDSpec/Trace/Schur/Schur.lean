module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceFrame


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
open Abelian

variable {ι G : Type} [Group G]

/-- Rule to compute the character of a representation from traces-of-powers data
on its ingredients. For instance any rational polynomial in the inputs. -/
structure Recipe (ι : Type) where
  trace : (ι → ℕ → ℂ) → ℂ
  equivariant (σ : ℂ →+* ℂ) (t : ι → ℕ → ℂ) :
    trace (fun i n => σ (t i n)) = σ (trace t)

/-- Built from letters of degree 1, direct sums and tensor products.
Also allow equivariant direct summands (thus in particular isomorphisms). -/
inductive Word (X : ι → Rho G) : ℕ → Rho G → Prop
  | zero (d : ℕ) : Word X d (.zero G)
  | triv : Word X 0 (.triv G)
  | letter (i : ι) : Word X 1 (X i)
  | prod {d : ℕ} {U V : Rho G} :
      Word X d U → Word X d V → Word X d (U.prod V)
  | tprod {d e : ℕ} {U V : Rho G} :
      Word X d U → Word X e V → Word X (d + e) (U.tprod V)
  | summand {d : ℕ} {U V : Rho G} (h : Word X d U)
      (i : V.ρ.IntertwiningMap U.ρ) (p : U.ρ.IntertwiningMap V.ρ)
      (hp : ∀ x, p (i x) = x) : Word X d V

variable {K : Type} [Field K]

/-- W is a degree-d construction with recipe r. -/
def Realizes (A : ι → Points K) (r : Recipe ι) (d : ℕ)
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (W : Rho (Galois K)) : Prop :=
  ∃ H : (i : ι) → H1 (A i) ℓ,
    Word (fun i => Rho.of (H i).ρ) d W ∧
    ∀ g, W.char g = r.trace (fun i n => (H i).ρ.character (g ^ n))

/-- Each root is an algebraic integer of some weight ≤ d,
holding for every algebraic conjugate. -/
def Weights (q d : ℕ) (Λ : Multiset ℂ) : Prop :=
  ∀ z ∈ Λ, IsIntegral ℤ z ∧ ∃ h : ℕ, h ≤ d ∧
    ∀ σ : ℂ →+* ℂ, ‖σ z‖ = (q : ℝ) ^ ((h : ℝ) / 2)

variable [NumberField K]

/-- Λ gives the roots on inertia invariants (geometric Frobenius). -/
def LocalRoots (F : Frame K) (v : F.V)
    (U : Rho (F.decomp v)) (Λ : Multiset ℂ) : Prop :=
  ∃ (g : F.decomp v) (P : Submodule ℂ U) (f : Module.End ℂ P),
    (g : Galois K) = (F.frob v)⁻¹ ∧
    (∀ x, x ∈ P ↔ ∀ i : F.decomp v, (i : Galois K) ∈ F.inertia v → U.ρ i x = x) ∧
    (∀ x : P, (f x : U) = U.ρ g x) ∧
    f.charpoly.roots = Λ

/-- Conclusions for a system of local roots indexed by twists.
In particular, equivariance and root integrality imply Euler polynomial coefficients
are in the ring of integers of the character field.
Finite image here suffices, without assuming continuity. -/
def Local (A : ι → Points K) (r : Recipe ι) (d : ℕ)
    (F : Frame K) (v : F.V) (L : Rho (F.decomp v) → Multiset ℂ) : Prop :=
  ∀ (τ : Rho (F.decomp v)), Finite ((F.decomp v) ⧸ τ.ρ.ker) →
    Weights (F.q v) d (L τ) ∧
    (∀ (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ], ℓ ≠ F.p v →
      ∀ W, Realizes A r d ℓ W →
        LocalRoots F v ((W.pull (F.decomp v).subtype).tprod τ) (L τ)) ∧
    (∀ (τ' : Rho (F.decomp v)) (σ : ℂ →+* ℂ),
      Finite ((F.decomp v) ⧸ τ'.ρ.ker) →
      (∀ g, σ (τ.char g) = τ'.char g) →
      (L τ).map σ = L τ')

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Schur
