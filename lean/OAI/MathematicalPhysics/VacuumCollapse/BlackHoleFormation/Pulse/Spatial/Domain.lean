module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.SpatialProfile
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.PrepProblem

/-!
# Domains and exact vacuum solutions in the dual wedge

Each wing is presented to continuation as a `Seed` with an overlap
band where a solution has already been constructed (for the future wing:
by a gauge transformation of the past solution). The AP coordinate v
already includes an arbitrary shift/reversal; no conjugations are implicit.
All bounds and smoothness will be local at finite points; no point at
spatial infinity is added.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

@[expose] public section
noncomputable section

open AP Set
open scoped Topology ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

namespace Wing

def start (A : ℝ) : Wing → ℝ
| .past => A
| .future => 3 * A

def range : Wing → Set ℝ
| .past => Icc 0 (7/5)
| .future => Ioc 0 1

def domain (w : Wing) (A : ℝ) (p : Pt) : Prop :=
  w.start A ≤ Real.exp p.t ∧ p.x ∈ w.range ∧ p.q ≠ 0

def band (w : Wing) (A : ℝ) (p : Pt) : Prop :=
  w.domain A p ∧ (match w with
    | .past => Real.exp p.t ≤ 2 * A
    | .future => 0.95 ≤ p.x)

end Wing

/-- The fields are indexed by raw AP coordinates. -/
abbrev Raw := AP.Pt → State

/-- Smooth solution in a wedge-shaped region (specified in cylinder
coordinates). -/
structure Works (P : Pt → Prop) (s : Raw) : Prop where
  cd (p) : P p → ∀ᶠ q in 𝓝 p.ap, ContDiffAt ℝ ∞ s q
  full (p) : P p → FullAt 1 (fun _ => 1) s p.ap
  equiv (p) : P p → EquivAt s p.ap

structure Seed where
  /-- Existing AP solution on the band. -/
  collar : Raw
  /-- Data at scri (unused on future wing). -/
  trace : Raw
  /-- Profile to subtract. -/
  crit : Crit

/-- Solution used for values on the whole initial section x = base. -/
def Seed.foot (seed : Seed) : Wing → Raw
  | .past => seed.trace
  | .future => seed.collar

structure PastSeed (A : ℝ) (seed : Seed) : Prop where
  collar_equiv : IsEquiv seed.collar
  trace_equiv : IsEquiv seed.trace
  scri (p : AP.Pt) : A ≤ p.v → p.w = 0 → p.u ≠ 0 →
    ScriAt 1 (fun _ => 1) seed.trace p ∧ ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ seed.trace q
  agree (p : AP.Pt) : p.v ∈ Icc A (2*A) → p.w = 0 → p.u ≠ 0 →
    seed.collar p = seed.trace p

structure Seed.Ok (w : Wing) (A : ℝ) (seed : Seed) : Prop where
  works : Works (w.band A) seed.collar
  good : seed.crit.Good
  past : w = .past → PastSeed A seed

structure Extends (w : Wing) (A : ℝ) (seed : Seed) (s : Raw) : Prop where
  works : Works (w.domain A) s
  equiv : IsEquiv s
  band (p : Pt) : w.band A p → s p.ap = seed.collar p.ap
  foot (p : Pt) : w.domain A p → p.x = w.base → s p.ap = seed.foot w p.ap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
