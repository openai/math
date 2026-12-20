module

public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Charge

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

/-- Permutations and weights for the Gaussian Euler model. `centered`
selects the comparison model, not whether the raw lane means vanish. -/
structure LaneData (Λ : Type) (r : ℕ) where
  w : Λ → ℝ
  π : Λ → Equiv.Perm (Fin r)
  centered : Bool

namespace LaneData

variable {Λ : Type} [Fintype Λ] {r : ℕ} (d : LaneData Λ r)

local notation "Par" => (Fin r → ℝ) × (Fin r → ℝ)

/-- Weighted inner product. -/
def dot (x y : Λ → ℝ) : ℝ := ∑ i, d.w i * (x i * y i)

/-- Raw slopes. -/
def raw (z : Par) (i : Λ) : ℝ := PermCharge.slope (d.π i) z.1 z.2

def mean (z : Par) : ℝ := ∑ i, d.w i * d.raw z i

/-- Comparison slopes. -/
def c (z : Par) (i : Λ) : ℝ :=
  if d.centered then d.raw z i - d.mean z else d.raw z i

def polar (z u : Par) (i : Λ) : ℝ :=
  (d.c (z.1, u.2) i + d.c (u.1, z.2) i) / 2

/-- Comparison Euler, with k = κ_i or 0. -/
def model (k : ℝ) (z u : Par) : ℝ :=
  d.dot (d.c z) (d.c u) - k * d.dot (d.polar z u) (d.polar z u)

def quart (z : Par) : ℝ := (∑ i, z.1 i ^ 4) + ∑ i, z.2 i ^ 4

def rawSq (z : Par) : ℝ := d.dot (d.raw z) (d.raw z)

/-- Scale for Euler error, bounded in expectation on Gaussian frames. -/
def errorScale (z u : Par) : ℝ :=
  (quart z + quart u) / r + d.rawSq (z.1, u.2) + d.rawSq (u.1, z.2)

/-- The formulas are used with probability weights. -/
structure Valid : Prop where
  pos : 0 < r
  nonneg (i) : 0 ≤ d.w i
  sum : ∑ i, d.w i = 1

end LaneData

end OAI.NumberTheory.BSD.RADCOM
