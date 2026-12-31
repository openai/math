module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bow
public import OAI.NumberTheory.Langlands.Price.CompareDefs
public import OAI.NumberTheory.Langlands.Price.MassDef
public import OAI.NumberTheory.Langlands.IsCharge
public import OAI.NumberTheory.Langlands.Price.RankDef

/-!
# Full-path visibility: bootstrap API

A ladder `Pᵢ` of prices, slowly changing (later representing geometric
height growth). Double path length and climb `s` rungs. Need initially weak
estimates `Rough` controlling the reading by the arrow rank (with very large
coefficient, and error times mass). Need scalar passive behavior of path
sources. Get a sharp bound for any initially norm-bounded reading satisfying
those weak estimates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal

open CategoryTheory Filter

variable {C : TriCat.{0}}

/-- The type of estimate to bootstrap. On narrow object in band
`[p+l,p+1-l]`, value bounded by `b` times rank and `e` times mass. -/
def Estimate (P : Price C) (a : Bow C) (f : C → ℝ) (l b e : ℝ) : Prop :=
  ∀ ⦃p X⦄, P.Icc (p+l) (p+1-l) X →
    |f X| ≤ b * P.rk p (a.β.app X) + e * P.mass X

structure Adjacent (P Q : Price C) : Prop where
  sends : P.Sends Q (𝟭 _) (1/128)
  mass_le : ∀ X, Q.mass X ≤ 2 * P.mass X
  mass_ge : ∀ X, P.mass X ≤ 2 * Q.mass X

/-- Both ends of the arrow have small displacement. -/
structure Tight (P : Price C) (a : Bow C) : Prop where
  src : P.Sends P a.A 0
  dst : P.Sends P a.T (1/128)

/-- Price ladder is tight enough for doubling each `s` rungs. -/
structure Ladder (P : ℕ → Price C) (s : ℕ) (a : Bow C) : Prop where
  adj (m) : Adjacent (P m) (P (m+1))
  tight (n) : Tight (P (s*n)) (a ^ (2^n : ℕ))
  next (n) : ∀ i ≥ s*n, Tight (P i) (a ^ (2^(n+1) : ℕ))

/-- Scalar behavior of the source of a path. -/
structure Scales (P : Price C) (a : Bow C) (f : C → ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  z (X) : P.Z (a.A.obj X) = r • P.Z X
  reading (X) : f (a.A.obj X) = r * f X
  rank (p X) : P.Icc (p+7/16) (p+1/2) X → P.rk p (a.β.app (a.A.obj X)) = r * P.rk p (a.β.app X)

/-- Weak poly-loss visibility of `f` suffices: e.g., Hölder type estimates
whose constants may grow exponentially with the rung. -/
def Rough (P : ℕ → Price C) (s : ℕ) (a : Bow C) (f : C → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ b : ℝ, 0 < b ∧
    ∀ᶠ n in atTop, Estimate (P (s*n)) (a ^ (2^n : ℕ)) f (7/16) (b^n) (e^n)

def cost (s : ℕ) : ℝ := 10^9 * 4096^s

def Sharp (P : ℕ → Price C) (s : ℕ) (a : Bow C) (f : C → ℝ) (c : ℝ) : Prop :=
  ∀ n, Estimate (P (s*n)) (a ^ (2^n : ℕ)) f (1/8) (c * 2^(s*n)) 0

/-- Bootstrap theorem interface. -/
def Bootstrap : Prop :=
  ∀ ⦃C : TriCat.{0}⦄ ⦃P : ℕ → Price C⦄ ⦃s : ℕ⦄ ⦃a : Bow C⦄ ⦃f : C → ℝ⦄ ⦃M : ℝ⦄,
    Ladder P s a →
    IsCharge f → (∀ n, ∃ r, Scales (P (s*n)) (a ^ (2^n : ℕ)) f r) →
    0 < M → (∀ X, |f X| ≤ M * (P 0).mass X) →
    Rough P s a f → Sharp P s a f (cost s * M)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Detect.Signal
