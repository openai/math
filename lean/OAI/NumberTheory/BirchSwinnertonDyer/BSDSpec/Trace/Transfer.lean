module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TraceFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Weak
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Seq


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace

open Abelian Filter Sums
open scoped BigOperators

variable {K D : Type} [Field K] [NumberField K] [Group D]

/-- Invariants under the kernel, viewed as a representation of the
quotient. -/
def Rho.invKer {G : Type} [Group G] (V : Rho G) (π : G →* D)
    (hπ : Function.Surjective π) : Rho D :=
  (Rho.of (V.ρ.quotientToInvariants π.ker)).pull
    (QuotientGroup.quotientKerEquivOfSurjective π hπ).symm.toMonoidHom

namespace Transfer

variable (F : Frame K) (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]

/-- Trace-input size, field and integrality (T), after discarding
finitely many places. -/
def SmallT (E : IntermediateField ℚ ℂ) (α : ℝ) (a : F.V → ℂ) : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ v in cofinite,
    a v ∈ E ∧ IsIntegral ℤ (a v) ∧
    ∀ σ : ℂ →+* ℂ, ‖σ (a v)‖ ≤ C * (F.q v : ℝ) ^ α

def Unram (V : Rho (Galois K)) : Prop :=
  ∀ᶠ v in cofinite, F.inertia v ≤ V.ρ.ker

/-- The hypotheses on the input representation. -/
structure Quality (E : IntermediateField ℚ ℂ) (α : ℝ) (V : Rho (Galois K)) : Prop where
  finite : FiniteDimensional ℚ E
  nonneg : 0 ≤ α
  weak : Weak ℓ V.char
  unram : Unram F V
  small : SmallT F E α (V.char ∘ F.frob)

abbrev Active (α : ℝ) : Prop := α - 1/2 < (⌊α⌋₊ : ℝ)

def m (α : ℝ) : ℕ := if Active α then ⌊α⌋₊ else 0

def untwist (V : Rho (Galois K)) (n : ℕ) : Rho (Galois K) :=
  V.twist (invMonoidHom.comp (cyclo K ℓ ^ n))

/-- Cyclotomic multiplicity space at exponent n. In the theorem,
apply this to the semisimplification. -/
def piece (V : Rho (Galois K)) (π : Galois K →* D)
    (hπ : Function.Surjective π) (n : ℕ) : Rho D :=
  (untwist ℓ V n).invKer π hπ

/-- The possible main-term representation. -/
def head (α : ℝ) (V : Rho (Galois K)) (π : Galois K →* D)
    (hπ : Function.Surjective π) : Rho D :=
  if Active α then piece ℓ V π hπ (m α) else .zero D

/-- Main-term multiplicity in the trivial-quotient case. -/
def tate (α : ℝ) (V : Rho (Galois K)) : ℕ :=
  if Active α then (untwist ℓ V (m α)).invDim else 0

def cost (L : Type) [Field L] [NumberField L] (n B : ℕ) (α : ℝ) : ℝ :=
  ((Module.finrank ℚ L ^ 2 * n ^ 2 * B : ℕ) : ℝ) * α

def ClassFn (b : D → ℂ) : Prop := ∀ x g, b (x * g * x⁻¹) = b g

def compositum (E : IntermediateField ℚ ℂ) (θ : Rho D) : IntermediateField ℚ ℂ :=
  E ⊔ IntermediateField.adjoin ℚ (Set.range θ.char)

/-- Dimension-and-field budget for the constituents tested by b.
The character pairing condition detects exactly the irreducibles
appearing with nonzero coefficient in b when b is a class function. -/
def Budget [Fintype D] (E : IntermediateField ℚ ℂ) (b : D → ℂ) (B : ℕ) : Prop :=
  ∀ θ : Rho D, θ.Irred → (𝔼 g, b g * θ.char g⁻¹) ≠ 0 →
    Module.finrank ℚ (compositum E θ) * θ.dim ^ 2 ≤ B

open scoped ContDiff Topology

/-- Smoothly tested limit identifying a main term, after
normalization by n^m. -/
def Identifies (d : ℕ → ℂ) (r : ℝ) (M : ℂ) : Prop :=
  ∀ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    Tendsto
      (fun X => test (fun n => (↑((n : ℝ) ^ (-r)) : ℂ) * d n) X ψ)
      atTop (𝓝 (M * ∫ t, ψ t))

/-- The conclusions for a **semisimple** V. By `RhoGoal` one may apply
this with the semisimplification: character preserved and kernel
enlarged, hence same traces and still unramified. -/
def Bounds [Fintype D] (E : IntermediateField ℚ ℂ) (α : ℝ)
    (V : Rho (Galois K)) (π : Galois K →* D)
    (hπ : Function.Surjective π) : Prop :=
  let T := head ℓ α V π hπ
  let t := T.char
  let r : ℝ := m α
  let g v := π (F.frob v)
  let a v := V.char (F.frob v)
  let z v := a v - (F.q v : ℂ) ^ m α * t (g v)
  (∀ h : ℕ, α < h → (piece ℓ V π hπ h).dim = 0) ∧
  (∃ W, V.Iso (((T.pull π).twist (cyclo K ℓ ^ m α)).prod W)) ∧
  (∀ x, t x ∈ E ∧ IsIntegral ℤ (t x)) ∧
  ∀ b : D → ℂ, ClassFn b → ∀ B, Budget E b B →
    let Z := cost K (V.dim - T.dim) B α
    let M := 𝔼 x, t x * b x
    (∀ c, (∀ᶠ v in cofinite, c v = z v * b (g v)) →
      Rate (aggregate F.q c) α 0 0 Z) ∧
    (∀ c, (∀ᶠ v in cofinite, c v = a v * b (g v)) →
      Rate (aggregate F.q c) α r M Z ∧
      (Active α → Identifies (aggregate F.q c) r M))

end Transfer

open Transfer

/-- Number-field prime estimates, with the general class-function
test and identification of the main-term character. Includes the
Chebotarev estimate (`Z=0`). -/
def TransferGoal (F : Framing) : Prop :=
  ∀ (D : Type) [Group D] [Fintype D],
    (∀ (E : IntermediateField ℚ ℂ), FiniteDimensional ℚ E →
      (∀ θ : Rho D, FiniteDimensional ℚ (compositum E θ)) ∧
      (∀ b : D → ℂ, Budget E b (Module.finrank ℚ E * Fintype.card D))) ∧
    ∀ (K : Type) [Field K] [NumberField K]
      (π : Galois K →* D) (hπ : Function.Surjective π),
      IsOpen (π.ker : Set (Galois K)) →
      (∀ b : D → ℂ, ClassFn b → ∀ c,
        (∀ᶠ v in cofinite, c v = b (π ((F K).frob v))) →
        Rate (aggregate (F K).q c) 0 0 (𝔼 x, b x) 0) ∧
      (∀ (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] E α (V : Rho (Galois K)),
        Quality (F K) ℓ E α V → V.Semisimple → Bounds (F K) ℓ E α V π hπ)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
