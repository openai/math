module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale

/-!
# Frequencies (V.D; also Rf, Ri)

The `[Freq]` parameter supplies a nominal large frequency `Freq.N : Hy ℝ`.
Always relative to level zero (standard = absolute). Open `Ultra`, `Stat`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra

class Freq where
  N : Hy ℝ
  huge : Huge 0 N

variable [Freq]
local notation "N" => Freq.N

/-- Losses smaller than any positive power of N. -/
def subpow : Budget := .subpow 0 N

/-- Arbitrary polynomial losses. -/
def poly : Budget := .poly 0 N

scoped notation:50 x:51 " ≲ₛ " y:51 => Budget.Bound subpow x y
scoped notation:50 x:51 " ≐ₛ " y:51 => Budget.SameOrder subpow x y
scoped notation:50 x:51 " ≺ₛ " y:51 => Budget.StrictBound subpow x y

/-- A spatial or spacetime frequency scale. -/
structure Scale (p : Hy ℝ) : Prop where
  pos : Ev (0 < p)
  lower : 1 ≲ₛ p
  upper : p ≲ₛ N ^ 10

/-- A frequency scale separated by a power from 1. -/
structure High (p : Hy ℝ) : Prop where
  pos : Ev (0 < p)
  large : 1 ≺ₛ p
  upper : p ≲ₛ N ^ 10

/-- Deep truncation frequency (chosen to dwarf all `Scale`s). -/
def capFreq : Hy ℝ := N ^ 100

/-- Valid magnitude envelope: nonzero; both it and its reciprocal polynomial.
No sign requirement; used for magnitude comparisons only. -/
abbrev Tame (A : Hy ℝ) : Prop := A ≐[poly] 1

/-- Negligible even allowing arbitrary polynomial costs. -/
abbrev Tiny (x : Hy ℝ) : Prop := x ≺[poly] 1

/-- Uniformly tiny pointwise difference; we do not quotient and this does
not include any derivative bounds. -/
def Fuzz {X : Type*} {E : Type*} [PseudoMetricSpace E] (f g : Hy (X → E)) : Prop :=
  ∀ x : Hy X, Tiny (dist (f x) (g x))

scoped infix:50 " ≋ " => Fuzz

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat
