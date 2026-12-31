module

public import Mathlib.Algebra.Order.GroupWithZero.Basic

/-! # Products bounded by one -/

namespace OAI.Analysis

public section
namespace NormEstimates.ProductBound

variable {M : Type*} [MonoidWithZero M] [Preorder M] [MulPosMono M] {a b : M}

/-- Only the right factor needs to be nonnegative. -/
theorem le_one (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  le_trans (mul_le_of_le_one_left hb₀ ha) hb

end NormEstimates.ProductBound

end

end OAI.Analysis
