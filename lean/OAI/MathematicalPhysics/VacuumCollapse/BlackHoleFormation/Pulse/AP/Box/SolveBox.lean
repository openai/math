module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Base

/-!
# Closed AP rectangles

Displayed on lifted coordinates `p = ((v,w),u)` on the spin frame
bundle. Always saturated in u ≠ 0. The v interval is [lo,hi];
the w interval [bot(v),top(v)] can move. We call v = lo the axis
and w = bot(v) the base.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

@[expose] public section

open Set
open scoped ContDiff Topology

/-- Closed AP rectangle data (lifted set `B.set`). -/
structure Box where
  lo : ℝ
  hi : ℝ
  bot : ℝ → ℝ
  top : ℝ → ℝ

namespace Box

variable (B : Box)

/-- Positive side lengths and smooth faces (through neighborhoods). -/
structure Good : Prop where
  time : B.lo < B.hi
  depth (v) : v ∈ Icc B.lo B.hi → B.bot v < B.top v
  cd_bot (v) : v ∈ Icc B.lo B.hi → ∀ᶠ u in 𝓝 v, ContDiffAt ℝ ∞ B.bot u
  cd_top (v) : v ∈ Icc B.lo B.hi → ∀ᶠ u in 𝓝 v, ContDiffAt ℝ ∞ B.top u

/-- Lifted rectangle. -/
def set : Set Pt :=
  {p | p.v ∈ Icc B.lo B.hi ∧ p.w ∈ Icc (B.bot p.v) (B.top p.v) ∧ p.u ≠ 0}

def axis : Set Pt := {p ∈ B.set | p.v = B.lo}
def base : Set Pt := {p ∈ B.set | p.w = B.bot p.v}

def corner : Set Pt := B.axis ∩ B.base

/-- Quadrant for germ assertions at the incoming faces. -/
def quadrant : Set Pt :=
  {p | B.lo ≤ p.v ∧ B.bot p.v ≤ p.w ∧ p.u ≠ 0}

def front : Set Pt := {p ∈ B.quadrant | p.v = B.lo}
def bottom : Set Pt := {p ∈ B.quadrant | p.w = B.bot p.v}

/-- Enlargement (no extension backwards or below). -/
def grow (δ : ℝ) : Box where
  lo := B.lo
  hi := B.hi + δ
  bot := B.bot
  top v := B.top v + δ

end Box

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
