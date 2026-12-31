module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.FarAxisJet
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Weight
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Bill
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.KerrTest

/-!
# Rates in the far region

This is the accounting context for our pointwise tame estimates.
After committing to one energy level, we have two orders of
differentiation, high and low (roughly half as many derivatives); see
`Jet.Counter`. We will refer to four main prices:

* R: radiative low price.
* U: high premium for the weakly dissipating, inward block.
* V: high premium for the complementary, outward block.
* G: high premium for connection variables.

So for instance the high price of the inward component is RU.
These are relative to the discrepancy scale ε. They depend on:

* x (here also called X), assumed positive infinitesimal;
* y ≥ x up to constants, including integrable time weights;
* H, the amplitude scale (probe amplitude divided by square root
  of energy weight).

There is no assumption on H other than positivity! We may divide
by x and y but not e.g. assume U is large: a "premium" may be a
discount.

See `Far.Prices` for the precise field budgets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra Jet
open scoped ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable {d : Drum}

/-- Parameters for pricing at a point. -/
structure Market (d : Drum) where
  l : Level
  n : ℕ
  ε : Hy ℝ
  p : Probe d.zone
  y : Hy ℝ

namespace Market

variable (s : Market d)

def c : Counter d.zone Axis :=
  ⟨d.vec, s.p.x, (s.n+1)/2, s.n, by omega, by omega⟩

section
variable [UIdx]

def X : ℝ := x s.p.x
def H : ℝ := s.p.A / √(farWeight s.l s.p.x)
def R : ℝ := s.X ^ (-13/8 : ℝ)
def U : ℝ := s.H * s.X ^ (13/8 : ℝ) / √s.y
def V : ℝ := s.H * s.X ^ (9/8 : ℝ)
def G : ℝ := s.H * s.X ^ (3/2 : ℝ)

end

structure Good : Prop where
  tiny : s.X ≺ 1
  pos : Ev (0 < s.y)
  lower : s.X ≲ s.y
  upper : s.y ≲ 1

end Market
end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far
