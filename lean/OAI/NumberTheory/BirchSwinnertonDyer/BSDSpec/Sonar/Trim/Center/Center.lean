module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Stage


set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim

open Choir Matrix Set Filter
open scoped Topology

namespace Center

open Abelian
open scoped ComplexConjugate

/-! ### Where to listen -/

def L (R : ℝ) := Real.log R / 100
def m (R Y : ℝ) := Real.log (3 + |Y| + R)
def beta (R Y : ℝ) := 1 + Real.log (m R Y / Real.log R)
def depth (B R Y : ℝ) := B * beta R Y / Real.log R

def window (B R Y : ℝ) := box (depth B R Y) R Y

def Eligible (R Y : ℝ) : Prop :=
  100000 * Real.log (m R Y) ≤ R * Real.log R

def Valid (B R Y δ : ℝ) (ρ : ℂ → ℂ) (obs : Report) : Prop :=
  Fits (window B R Y) ρ (δ*R*Real.log R) (δ*R*Real.log R) (δ*R) obs

/-! ### What to recover -/

/-- A table on rational primes. We use it only in a particular band. -/
abbrev Table := FinitePrime ℚ → ℂ

def band (R : ℝ) : Set (FinitePrime ℚ) :=
  {p | |Real.log (q p) - 6*L R| ≤ L R/2}

open Classical in
def primes (R : ℝ) : Finset (FinitePrime ℚ) :=
  if h : (band R).Finite then h.toFinset else ∅

def weight (R : ℝ) (p : FinitePrime ℚ) : ℝ :=
  Real.log (q p) / (L R * q p)

def errSq (R : ℝ) (t u : Table) : ℝ :=
  ∑ p ∈ primes R, weight R p * ‖t p - u p‖ ^ 2

def paired (R : ℝ) (t u : Table) : ℂ :=
  ∑ p ∈ primes R, weight R p * (t p * conj (u p))

/-- Rule based only on the box parameters B,R,Y, producing a table
from a single observation. -/
abbrev Reader := ℝ → ℝ → ℝ → Report → Table

variable {I : Type} [Fintype I] (X : I → Voice)

def truth (a : I → ℂ) : Table :=
  fun p => tone X a p 1 / Real.sqrt (q p)

/-! ### Guarantees -/

def Uses (read : Report → Table) (W : Set ℂ) : Prop :=
  ∃ S : Finset (ℂ → ℂ), (∀ f ∈ S, Query W f) ∧
    ∀ obs obs' : Report, (∀ f ∈ S, obs f = obs' f) → read obs = read obs'

/-- Counting distinct poles. `many`: any cover of the height interval by
k short intervals (or sets of heights); conclusion counts members of
the cover each individually containing many distinct poles. -/
structure Counts (B R Y δ : ℝ) (ρ : ℂ → ℂ) : Prop where
  total : δ*R*Real.log R ≤ spots (window B R Y) ρ
  many (k : ℕ) (S : Fin k → Set ℝ) (center : Fin k → ℝ) :
    depth B R Y ≤ R → (k : ℝ) ≤ 4*R / depth B R Y →
    (∀ y, |y - Y| ≤ R → ∃ i, y ∈ S i) →
    (∀ i, ∀ y ∈ S i, |y - center i| ≤ depth B R Y) →
    δ*k ≤ ({i | δ * beta R Y ≤
            spots (window B R Y ∩ {z | z.im ∈ S i}) ρ} : Set (Fin k)).ncard

/-- Properties in one window. -/
structure Good (H ε : ℝ) (read : Reader) (B R Y δ : ℝ) : Prop where
  uses : Uses (read B R Y) (window B R Y)
  estimate {a : I → ℂ} {obs : Report} :
    h X a ≤ H → Valid B R Y δ (mix X a) obs →
    errSq R (read B R Y obs) (truth X a) < ε^2
  compare {a a' : I → ℂ} {obs obs' : Report} :
    h X a ≤ H → Valid B R Y δ (mix X a) obs →
    h X a' ≤ H → Valid B R Y δ (mix X a') obs' →
    ‖paired R (read B R Y obs) (read B R Y obs') - pairing X a a'‖ < ε
  counts (a : I → ℂ) : 0 < h X a → Counts B R Y δ (mix X a)
  distinguish (a : I → ℂ) : h X a = 1 → ¬ Valid B R Y δ (mix X a) 0

/-- **Every center**. Single rule. Given norm bound H and desired accuracy ε,
take B (box) sufficiently large. We can fix δ (error allowances, also distinct
counts), getting accuracy on the whole norm ball, at every eligible Y once R is large.
No relation between H or ε and the pole counts needed as input. -/
structure Every : Prop where
  primes_eq (R : ℝ) : (↑(primes R) : Set (FinitePrime ℚ)) = band R
  total :
    Tendsto (fun R => ∑ p ∈ primes R, weight R p) atTop (𝓝 1)
  recovery :
    ∃ read : Reader, ∀ (I : Type) [Fintype I] (X : I → Voice) (H ε : ℝ),
      1 ≤ H → 0 < ε →
      ∀ᶠ B in atTop, ∃ δ : ℝ, 0 < δ ∧
        ∀ᶠ R in atTop, ∀ Y, Eligible R Y → Good X H ε read B R Y δ

end Center
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim
