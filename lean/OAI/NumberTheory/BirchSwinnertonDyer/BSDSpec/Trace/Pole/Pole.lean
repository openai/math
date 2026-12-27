module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Log.Log
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceMixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Transfer


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pole

open Abelian Log Sums Transfer Filter

variable {ι : Type}

/-- Euler continuation in Re s > α+1/2: unit / (s-m-1)^n.
Zero-free, and the only possible pole is at m+1, of order n.
Here and in Detail we intend α ≥ 0. -/
def HasPole (q : ι → ℕ) (Λ : ι → Multiset ℂ) (α : ℝ) (n : ℕ) : Prop :=
  (0 < n → Active α) ∧
  ∃ u : ℂ → ℂ, (∀ s : ℂ, α + 1/2 < s.re → AnalyticAt ℂ u s ∧ u s ≠ 0) ∧
    ∀ s : ℂ, α + 1 < s.re →
      HasProd (fun v ↦ factor (q v) (Λ v) s) (u s / (s - m α - 1)^n)

open scoped Classical in
/-- Partial zeta factors. -/
def zeta (q : ι → ℕ) (S : Finset ι) (v : ι) (s : ℂ) : ℂ :=
  if v ∈ S then 1 else (1 - (q v : ℂ) ^ (-s))⁻¹

/-- Cleared partial zeta function. -/
def IsZeta (q : ι → ℕ) (S : Finset ι) (u : ℂ → ℂ) : Prop :=
  (∀ s : ℂ, 1/2 < s.re → AnalyticAt ℂ u s ∧ u s ≠ 0) ∧
  ∀ s : ℂ, 1 < s.re → HasProd (fun v ↦ zeta q S v s) (u s / (s - 1))

structure Detail (q : ι → ℕ) (Λ : ι → Multiset ℂ) (α : ℝ) (n : ℕ) (Z : ℝ) : Prop where
  valid : Valid q Λ α
  hasPole : HasPole q Λ α n
  /-- In particular the continuation is ζ^S(s−m)^n exp(f(s)), by
  equality of absolutely convergent products far to the right,
  when the partial zeta statement holds as below. -/
  ratio (S : Finset ι) : ∃ f, SharpLog q
    (fun v s ↦ factor (q v) (Λ v) s / zeta q S v (s - m α) ^ n)
    α Z (maxBeta Z) f

variable {K : Type} [Field K] [NumberField K]
variable (F : Frame K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]

/-- Multiplicity for the τ twist; expects the semisimple part as input. -/
def mult (α : ℝ) (V τ : Rho (Galois K)) : ℕ :=
  if Active α then τ.homDim (untwist ℓ V (m α)) else 0

def Twisted (E : IntermediateField ℚ ℂ) (α : ℝ) (V τ : Rho (Galois K)) : Prop :=
  let E' := compositum E τ
  let T := τ.dual.tprod V
  let n := mult ℓ α V.ss τ
  IsMixed F ℓ E' α T ∧
  ∀ Λ : F.V → Multiset ℂ, Valid F.q Λ α →
    (∀ᶠ v in cofinite, (Λ v).sum = T.char (F.frob v)) →
    Detail F.q Λ α n (cost K (T.dim - n) (Module.finrank ℚ E') α)

/-- Hom dimensions and irreducibility over open subgroups. -/
def Hom (V V' W W' : Rho (Galois K)) : Prop :=
  ∀ H : Subgroup (Galois K), IsOpen (H : Set (Galois K)) →
    let f := H.subtype
    (V.ss.pull f).homDim (W.ss.pull f) = (V'.ss.pull f).homDim (W'.ss.pull f) ∧
    ((V.pull f).Irred ↔ (V'.pull f).Irred)

def Claim : Prop :=
  (∀ S : Finset F.V, ∃ u, IsZeta F.q S u) ∧
  ∀ (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ],
    (∀ E α V, IsMixed F ℓ E α V → ∀ τ : Rho (Galois K), τ.Artin →
      Twisted F ℓ E α V τ ∧
      ∀ (ℓ' : Nat.Primes) [Algebra ℚ_[ℓ'] ℂ] E' V', IsMixed F ℓ' E' α V' →
        (∀ᶠ v in cofinite, V.char (F.frob v) = V'.char (F.frob v)) →
        mult ℓ α V.ss τ = mult ℓ' α V'.ss τ) ∧
    ∀ w E E₂ V W, IsPure F ℓ E w V → IsPure F ℓ E₂ w W →
      ∀ (ℓ' : Nat.Primes) [Algebra ℚ_[ℓ'] ℂ] E' E₂' V' W',
        IsPure F ℓ' E' w V' → IsPure F ℓ' E₂' w W' →
        AgreeRoots F V V' → AgreeRoots F W W' →
        Hom V V' W W'

def Goal (F : Framing) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Claim (F K)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Pole
