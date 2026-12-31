module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcX
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Prod

/-!
# Parameters for V C and D

After two fixed regularities, six ordered choices.
The last, the number of dyadic annuli, determines the frequency N in D0.1.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

/-- Choose these first and keep fixed. -/
class Cut where
  /-- Regularity M of B1.2. -/
  M : ℕ
  /-- Nominal regularity m in D0.1. -/
  m : ℕ
  hM : 10000 ≤ M
  hm : 10^6 * M ≤ m

def baseReg [Cut] := Cut.m

/-- Raw parameters, giving (in order) `depth`, `count`, `alpha`, `J`, `bank`, `per`. -/
class Trial where
  d : ℕ
  c : ℕ
  a : ℕ
  j : ℝ
  b : ℕ
  p : ℕ

open Filter

def Trial.tails : Filter Trial :=
  atTop.bind fun d =>
  atTop.bind fun c =>
  atTop.bind fun a =>
  atTop.bind fun j =>
  atTop.bind fun b =>
  atTop.map fun p => ⟨d, c, a, j, b, p⟩

/-- For all sufficiently large parameters, each taken after the previous ones. -/
def UsuallyT (P : [Trial] → Prop) : Prop := ∀ᶠ i in Trial.tails, @P i

variable [Trial]

/-- Macro regularity, corresponding to n in D0.1. -/
def depth := Trial.d + 1

/-- Escape test count bound. -/
def count := Trial.c + 1

/-- The small α of B1.2 (with half-integral reciprocal); size of slow rates
relative to the log frequency decay rate. -/
def alpha := ((Trial.a + 1 : ℕ) + 1 / (2 : ℝ))⁻¹

/-- Nominal critical exponent less 1/2 (see First.Cycle.Target). We allow
this real parameter to prescribe the exact frequency decay rate `1/J`. -/
def J : ℝ := max 1 Trial.j

theorem J_pos : 0 < J := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- Frequency-independent bookkeeping constant, taken even after J. -/
def bank : ℝ := Trial.b + 1

/-- Number of dyadic annuli in a period. -/
def per := Trial.p + 1

instance : NeZero per := ⟨Nat.succ_ne_zero _⟩

/-- Echo length L. -/
def period := (per : ℝ) * Real.log 2

/-- Frequency N in D0.1. -/
def freq := Real.exp (period ^ (1/3 : ℝ))

/-- Parameter disk to vary four invariant rates. -/
def cube : Set (X 4) := {u | ‖u‖ ≤ 1}

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
