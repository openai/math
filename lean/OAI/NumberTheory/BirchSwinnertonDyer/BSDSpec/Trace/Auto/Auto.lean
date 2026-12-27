module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceMixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Fontaine
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto

open Abelian Filter
open scoped Topology

variable {K : Type} [Field K] [NumberField K]

/-- Multiset at each finite place. We care about these up to replacing
finitely many values. -/
abbrev Params (F : Frame K) := F.V → Multiset ℂ

variable {F : Frame K}

def twist (r : ℝ) (a : Params F) : Params F :=
  fun v => (a v).map fun x => (((F.q v : ℝ) ^ r : ℝ) : ℂ) * x

def dual (a : Params F) : Params F :=
  fun v => (a v).map (·⁻¹)

def pair (a b : Params F) : Params F :=
  fun v => (a v).bind fun x => (b v).map (x * ·)

/-! ## Euler products and completions -/

def denom (l : Multiset ℂ) : Polynomial ℂ :=
  (l.map fun x => 1 - Polynomial.C x * Polynomial.X).prod

/-- Local denominators as polynomials in q⁻ˢ; at almost all places
these are given by the parameters a. -/
def Factors (F : Frame K) (a : Params F) (D : F.V → Polynomial ℂ) : Prop :=
  (∀ v, (D v).coeff 0 = 1) ∧ ∀ᶠ v in cofinite, D v = denom (a v)

def localL (q : ℝ) (P : Polynomial ℂ) (s : ℂ) : ℂ :=
  (P.eval ((q : ℂ) ^ (-s)))⁻¹

/-- Euler product (for use only far to the right). -/
def euler (F : Frame K) (D : F.V → Polynomial ℂ) (s : ℂ) : ℂ :=
  ∏' v, localL (F.q v) (D v) s

/-- Products of conductor exponentials (includes function 1), gamma factors
and finite-place factors. -/
inductive Extra : (ℂ → ℂ) → Prop
  | exp (a b : ℂ) : Extra (fun s => Complex.exp (a * s + b))
  | real (b : ℂ) : Extra (fun s => Complex.Gammaℝ (s + b))
  | complex (b : ℂ) : Extra (fun s => Complex.Gammaℂ (s + b))
  | gamma (a : ℝ) (b : ℂ) (pos : 0 < a) : Extra (fun s => Complex.Gamma (a * s + b))
  | finite (q : ℝ) (P : Polynomial ℂ) (gt : 1 < q) (one : P.coeff 0 = 1) : Extra (localL q P)
  | mul {f g} : Extra f → Extra g → Extra (f * g)

def Continues (f Λ : ℂ → ℂ) : Prop :=
  Meromorphic Λ ∧ ∃ c : ℝ, ∀ s : ℂ, c < s.re → Λ s = f s

/-- Meromorphic with the given Euler product sufficiently far to the right
(up to extra factors). -/
def Completion (F : Frame K) (a : Params F) (Λ : ℂ → ℂ) : Prop :=
  ∃ D g, Factors F a D ∧ Extra g ∧ Continues (g * euler F D) Λ

/-- Functional equation, ignoring point values (poles etc.). -/
def FE (c : ℝ) (Λ Λ' : ℂ → ℂ) : Prop :=
  ∃ ε : ℂ → ℂ, Differentiable ℂ ε ∧ (∀ z, ε z ≠ 0) ∧ ∀ z,
    ∀ᶠ s in 𝓝[≠] z, Λ s = ε s * Λ' (c - s)

def RH (c : ℝ) (Λ : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, 0 < meromorphicOrderAt Λ z → z.re = c / 2

/-! ## Reflection of zeros -/

def arithmetic (F : Frame K) (V : Rho (Galois K)) : Params F :=
  fun v => V.roots (F.frob v)

/-- Products as in reflection of zeros. Each Euler product entering here is
evaluated at α+s, for α half the weight (bound). -/
inductive Product (B : Framing) : (ℂ → ℂ) → Prop
  | euler {K : Type} [Field K] [NumberField K] (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
      (E : IntermediateField ℚ ℂ) (α : ℝ) (V τ : Rho (Galois K))
      (D : (B K).V → Polynomial ℂ)
      (mix : IsMixed (B K) ℓ E α V) (art : τ.Artin)
      (fac : Factors (B K) (arithmetic (B K) (V.tprod τ.dual)) D) :
      Product B (fun s => Auto.euler (B K) D (α + s))
  | extra {f} : Extra f → Product B f
  | mul {f g} : Product B f → Product B g → Product B (f * g)

/-- Reflection theorem and convenient pure-weight version. -/
def Reflection (B : Framing) : Prop :=
  (∀ f g Λ Λ', Product B f → Product B g → Continues f Λ → Continues g Λ' →
    FE 1 Λ Λ' → RH 1 Λ) ∧
  ∀ {K : Type} [Field K] [NumberField K] (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
    (E : IntermediateField ℚ ℂ) (w : ℕ) (V : Rho (Galois K)),
    IsPure (B K) ℓ E w V → ∀ Λ, Completion (B K) (arithmetic (B K) V) Λ →
      FE (w+1) Λ Λ → RH (w+1) Λ

/-! ## Transfer -/

abbrev Square (n : ℕ) (L : Type) := Matrix (Fin n) (Fin n) L
/-- A representation with ℓ-adic coefficients (ℓ = p here). Images are
automatically invertible. Continuity where needed means with respect to
the usual topology on the absolute Galois group and the p-adic topology
on entries. -/
abbrev Rep (K : Type) [Field K] (p : Nat.Primes) (n : ℕ) :=
  Galois K →* Square n (PadicAlgCl p)

section
variable {p : Nat.Primes} {n : ℕ}

/-- Eigenvalues. -/
def spec (ι : PadicAlgCl p ≃+* ℂ) (m : Square n (PadicAlgCl p)) : Multiset ℂ :=
  (m.charpoly.map ι).roots

/-- Unramified with specified *geometric*-Frobenius eigenvalues. -/
def Matches (F : Frame K) (a : Params F) (ι : PadicAlgCl p ≃+* ℂ)
    (ρ : Rep K p n) (v : F.V) : Prop :=
  (∀ g ∈ F.inertia v, ρ g = 1) ∧ spec ι (ρ ((F.frob v)⁻¹)) = a v

/-- No nontrivial proper invariant subspace (we use this when n ≠ 0; we test over
the algebraically closed coefficient field itself). -/
def Irred (ρ : Rep K p n) : Prop :=
  ∀ S : Submodule (PadicAlgCl p) (Fin n → PadicAlgCl p),
    (∀ g, ∀ x ∈ S, (ρ g).mulVec x ∈ S) → S = ⊥ ∨ S = ⊤

def RootsOfUnity (ζ : ℕ → PadicAlgCl p) : Prop :=
  (∀ i, IsPrimitiveRoot (ζ i) (p.val ^ i)) ∧ ∀ i, ζ (i+1) ^ p.val = ζ i

variable {ζ : ℕ → PadicAlgCl p}

def Fil (M : Fontaine p ζ) {r d : ℕ} (C : Matrix (Fin r) (Fin d) M.D)
    (j : Fin d) (i : ℤ) : Prop :=
  ∀ k, C k j / M.t ^ i ∈ M.plus

/-- A piece of crystalline data. C is a matrix of periods; on the
ℚp-space with basis its columns there is a Frobenius φ. On a quotient
after scalar extension (projection P), its f-th power induces W with
given spectrum a. Filtration jumps of the columns belong to J. -/
def Crystal (M : Fontaine p ζ) (J : Finset ℤ) (ι : PadicAlgCl p ≃+* ℂ)
    (f n : ℕ) (a : Multiset ℂ) : Prop :=
  ∃ (r d : ℕ) (C : Matrix (Fin r) (Fin d) M.D) (φ : Square d ℚ_[p])
    (P : Matrix (Fin n) (Fin d) (PadicAlgCl p)) (W : Square n (PadicAlgCl p)),
    (∀ i j, C i j ∈ M.cris) ∧
    (∀ x : Fin d → ℚ_[p], C.mulVec (fun i => M.scalar (x i)) = 0 → x = 0) ∧
    C.map M.φ = C * φ.map M.scalar ∧
    Function.Surjective P.mulVec ∧
    P * (φ ^ f).map (algebraMap _ _) = W * P ∧
    spec ι W = a ∧
    ∀ j, ∀ i ∉ J, Fil M C j i → Fil M C j (i+1)

end

def charPoly (l : Multiset ℂ) : Polynomial ℂ :=
  (l.map fun x => Polynomial.X - Polynomial.C x).prod

/-- Package for almost-all-place parameters in cohomological normalization:
purity, realization by Galois representations, crystalline data at
residue characteristic.

* Take the same cofinite set of good v, the same number field E,
  weight w and filtration jump list J throughout.
* Geometric Frobenius realizes a at good v, away from places over p.
* At good v over p we look only for crystalline data giving the
  parameters; we need not ask how related to ρ. Read this clause with
  M a copy of Fontaine's period rings, with a cyclotomic coordinate
  given by ζ (compatible primitive roots of unity).
-/
def Realized (F : Frame K) (n : ℕ) (a : Params F) : Prop :=
  ∃ (good : Set F.V) (w : ℤ) (J : Finset ℤ) (E : IntermediateField ℚ ℂ),
    good ∈ cofinite ∧ FiniteDimensional ℚ E ∧
    (∀ v ∈ good,
      (a v).card = n ∧
      (∀ i, (charPoly (a v)).coeff i ∈ E) ∧
      ∀ x ∈ a v, ∀ σ : ℂ →+* ℂ, ‖σ x‖ = (F.q v : ℝ) ^ ((w : ℝ) / 2)) ∧
    ∀ (p : Nat.Primes) (ι : PadicAlgCl p ≃+* ℂ),
      (∃ ρ : Rep K p n, Continuous ρ ∧
        ∀ v ∈ good, F.p v ≠ p → Matches F a ι ρ v) ∧
      ∀ v ∈ good, F.p v = p → ∀ f : ℕ, F.q v = p.val ^ f →
        ∀ ζ, RootsOfUnity ζ → ∀ M : Fontaine p ζ,
          Crystal M J ι f n (a v)

/-- Cohomological shift. -/
def coh (n : ℕ) (b : Params F) : Params F :=
  twist (((n : ℝ) - 1)/2) b

def Eligible (F : Frame K) (n : ℕ) (b : Params F) : Prop :=
  0 < n ∧ Realized F n (coh n b)

/-- Up to finitely many places, u is a positive real rescaling of b with
determinant of norm one. -/
def Normalizes (b u : Params F) : Prop :=
  ∀ᶠ v in cofinite, ‖(u v).prod‖ = 1 ∧
    ∃ r : ℝ, 0 < r ∧ u v = (b v).map (fun x => (r : ℂ) * x)

/-- Transfer theorem. -/
def Transfer (F : Frame K) : Prop :=
  ∀ (n : ℕ) (b u : Params F), Eligible F n b → Normalizes b u →
    -- completed standard
    (∀ Λ Λ', Completion F u Λ → Completion F (dual u) Λ' →
      FE 1 Λ Λ' → RH 1 Λ) ∧
    -- completed Rankin–Selberg
    (∀ (m : ℕ) (b₂ u₂ : Params F), Eligible F m b₂ → Normalizes b₂ u₂ →
      ∀ Λ Λ', Completion F (pair u u₂) Λ →
        Completion F (pair (dual u) (dual u₂)) Λ' →
        FE 1 Λ Λ' → RH 1 Λ) ∧
    -- absolute irreducibility at every coefficient place
    (∀ Λ, Completion F (pair u (dual u)) Λ → -1 ≤ meromorphicOrderAt Λ 1 →
      ∀ (p : Nat.Primes) (ι : PadicAlgCl p ≃+* ℂ) (ρ : Rep K p n),
        Continuous ρ → (∀ᶠ v in cofinite, Matches F (coh n b) ι ρ v) → Irred ρ)

def Goal (B : Framing) : Prop :=
  Reflection B ∧ ∀ (K : Type) [Field K] [NumberField K], Transfer (B K)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Auto
