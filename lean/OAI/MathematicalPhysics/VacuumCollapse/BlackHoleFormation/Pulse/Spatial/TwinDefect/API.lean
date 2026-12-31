module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad.Field
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Quad.Tame
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wing.QuadDomain
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Wing

/-!
# Matching of spatial secants

On either wing, the discrepancy (defect) between limiting variations on the two
sides of a quadruple must vanish if it vanishes in incoming data. We need only
local pair estimates (conormal ones towards past scri). Parameters here, including
the aperture, are standard.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.TwinDefect

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open scoped Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

def Scri (w : Wing) (A : ℝ) (p : Pt) : Prop :=
  w = .past ∧ A < Real.exp p.t ∧ p.x = 0 ∧ p.q ≠ 0

structure Input (w : Wing) (A : ℝ) (k : ℕ) (θ : Quad) (s : Hy (Four → Raw)) : Prop where
  a : 0 < A
  order : 1 ≤ k
  works : Ev (∀ i, Works (w.domain A) (s i) ∧ Safe (w.domain A) (s i))
  bounds (i j) : ∃ d : Hy ℝ, θ.Pace i j d ∧
    ∀ z, z ∈ w.core A ∨ Scri w A z →
    ∀ p : Hy Pt, Near (𝓝 z) p → Ev (p ∈ w.core A) →
      Twin d (k + 1) 1 (fun b y => s (cond b j i) (p.zoom y).ap) p
  collar (p) : p ∈ w.core A → (w = .past → Real.exp p.t < 2 * A) →
    (w = .future → 0.95 < p.x) →
    θ.Smooth (fun i => s i p.ap)
  scri (p) : Scri w A p → θ.Smooth (fun i => s i p.ap)

class Tool : Prop where
  smoothAt {w A k θ s} : Input w A k θ s → ∀ p ∈ w.core A,
    θ.SmoothAt k s (Quad.limitFn s) p.ap

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.TwinDefect
