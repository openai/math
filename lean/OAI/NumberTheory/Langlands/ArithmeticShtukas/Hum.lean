module

public import OAI.NumberTheory.Langlands.LMS.Defs

/-! A normalized positive probe in LMS, respecting discarded tensor
factors. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} {A B : Row C}

/-- Probe with a variable bottom edge on the auxiliary row and a
background. Normalized to 1-Lipschitz in the *smaller* measured row.
Order of inputs: edge, background, variable. -/
def hum (h : A.Same B) (l : S B) (z : S h.sum) (x : S A) : ℝ :=
  (h.sum.dim / A.dim) * rk (z ⊔ S.sum h x l)

end OAI.NumberTheory.Langlands.ArithmeticShtukas
