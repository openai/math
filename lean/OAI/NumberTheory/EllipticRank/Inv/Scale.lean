module

public import Mathlib.Basic.Real.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv

/-- Inventory scales.

`J`: token depth bound,
`l`: inverse discount,
`G`: inverse volume-proportional slack,
`M`: LP range, also inverse absolute slack.
`B`: rebate depth,
`L`: cash coefficient. -/
structure Scale where
  J : ℕ
  l : ℕ
  G : ℕ
  M : ℕ
  B : ℝ
  L : ℝ

  large : 10^6 ≤ J
  J_le : J ≤ l
  l_le : (l : ℝ) ^ 32 ≤ L
  L_le : L ^ 32 ≤ G
  G_le : (G : ℝ) ^ 64 ≤ M
  M_le : M ≤ 2 ^ J
  B_le : B ≤ l
  B_ge : 1 ≤ B

namespace Scale

variable (p : Scale)

/-- Discount fraction. -/
def disc : ℝ := (p.l : ℝ)⁻¹

/-- Error allowance as a function of volume (e.g. for height transactions). -/
def slack (v : ℝ) : ℝ := (p.M : ℝ)⁻¹ + v / p.G

/-- Large limit for wallet laws, e.g. on cash bill length. -/
def H : ℝ := (p.M : ℝ) ^ (p.J ^ 4)

def dust : ℝ := p.H⁻¹

/-- Per-item error allowance (before further scale factors), e.g. per coupon in a bill. -/
def fee (v : ℝ) : ℝ := p.dust + v / (p.G : ℝ) ^ 64

end Scale

end OAI.NumberTheory.EllipticRank.Inv
