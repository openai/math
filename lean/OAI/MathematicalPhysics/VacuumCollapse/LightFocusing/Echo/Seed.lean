module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Statement
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthTests
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthMark
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Chart

/-!
# What we take from the periodic construction
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo

set_option autoImplicit false

open Set Filter Topology Real
open StableAttractors.Cyl
open StableAttractors.First

@[expose] public section
open StableAttractors

/-- Open cone complement. -/
def domain (e : ℝ) := {x : X 4 | ¬ e * len x ≤ x 0}

/-- Geometry with optical tests, and vacuum on `domain e` in the
punctured-space chart. That domain contains the whole inner chart,
and as much of the outer chart as needed (through the horizon). -/
structure Seed (k : ℕ) where
  e : ℝ
  g : GField
  h : Side → Horizon
  m : Mark
  L : ℝ
  pos : 0 < L
  he : 0 < e
  ein_zero : ∀ x ∈ domain e, ein g x = 0
  dilation : ∀ x, g (exp L • x) = g x
  inner : MapsTo (pun .inner) (tube 1) (domain e)
  outer : ∀ {x}, x ∈ tube 1 → 0 ≤ gap (h .outer) x → pun .outer x ∈ domain e
  good : Good (max 20 k) (toPair g)
  horizon : ∀ s, IsHorizon (max 20 k) s (toPair g s) univ (h s)
  periodic : ∀ s, Periodic (h s) L
  mark : IsMark (toPair g .inner) L m
  slow : m.v.κ < 1
  on_graph : ∀ t, gap (h .inner) (m.x t) = 0
  signs : Signs (phys ell (toPair g) .inner) m.x
  reach : Reach (toPair g) (h .inner) (h .outer)

namespace Seed

variable {k : ℕ} (S : Seed k)

abbrev D := domain S.e
abbrev G := toPair S.g
abbrev P := phys ell S.G

def sheet (s : Side) : Sheet := ⟨pun s, S.h s⟩

def ray (t : ℝ) := pun .inner (S.m.x t)

/-- Kretschmann scalar along the marked ray. -/
def K (t : ℝ) := kretsch S.g (S.ray t)

end Seed

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo
