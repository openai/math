module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

variable (p : ℕ) [Fact p.Prime]

/-- An approximate derivation. -/
structure Jet where
  D : PadicAlgCl p → ℂ_[p]
  add (x y : PadicAlgCl p) : ‖D (x + y) - D x - D y‖ ≤ max ‖x‖ ‖y‖
  mul (x y : PadicAlgCl p) : ‖D (x * y) - x * D y - y * D x‖ ≤ ‖x‖ * ‖y‖

/-- The ordinary valuation is bounded below, in units of primes. -/
def VBound {E : Type*} [Norm E] (x : E) (c : ℝ) : Prop := ‖x‖ ≤ (p : ℝ) ^ (-c)

/-- The ordinary valuation equals this value, in units of primes. -/
def VExact {E : Type*} [Norm E] (x : E) (c : ℝ) : Prop := ‖x‖ = (p : ℝ) ^ (-c)

variable {p}

/-- Jet estimates. -/
structure JBound (x : PadicAlgCl p) (c d : ℝ) : Prop where
  val : VBound p x c
  der (j : Jet p) : VBound p (j.D x) d

/-- Jet estimates where ordinary valuation is exact. -/
structure JExact (x : PadicAlgCl p) (c d : ℝ) : Prop where
  val : VExact p x c
  der (j : Jet p) : VBound p (j.D x) d

end OAI.NumberTheory.Beal
