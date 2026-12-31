module

public import OAI.MathematicalPhysics.VacuumCollapse.IVPoleIllumination
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Ex
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.Config
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Trim.SquareTrimAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.SplitArmed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.System
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# East gauge and markers on the surgery neighborhood

This interface packages the expanding gauge choice at a successful
illuminated disk point, reflection to the expanding clock (including
illumination), and access to the periodic obstruction map for Mc.

We keep a fixed configuration and vary only the vacuum input. Throughout
the neighborhood, the first obstruction vanishes on every successful vacuum.
At its zeros, activating both the differential and the quadratic rank
properly arms the expanding spectral marker. These ties all concern the
same setup (up to automatic rebasing).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open Stabilization.Branching

open Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Cyl SmoothBranching.Stab Stabilization.Branching.Stab Stabilization.Branching.Cal
open scoped Topology SmoothBranching.FastInstances

variable {d : ℕ}

namespace Mc
open SmoothBranching

/-- Transfer of matrix activations: line increments yielding the desired
variation of the obstruction also yield the target matrix variation. -/
def Transfer (p n : ℕ) (g : Fabric)
    (A M : Fabric → (V d →L[ℝ] V d)) : Prop :=
  ∀ target, ∃ y, ∀ v, (Cyc.gauge p n).mem v →
    HasDerivAt (fun t : ℝ => A (g + t • v)) y 0 →
    HasDerivAt (fun t : ℝ => M (g + t • v)) target 0

variable (c : Config d) (t : Trim d)

abbrev M (p : ℕ) (g : Fabric) :=
  c.mat (shift p) (geP g)

abbrev A (p : ℕ) (g : Fabric) :=
  t.D1 c.γ (shift p) (c.cell (shift p) (geP g))

abbrev Q (p : ℕ) (g : Fabric) :=
  t.D2 c.γ (shift p) (c.cell (shift p) (geP g))

/-- Bridges available locally around a success. -/
structure Bridge (θ : Turf) (p n : ℕ) (g : Fabric) : Prop where
  live : c.Live θ (shift p) (geP g)
  success (hb : Cyl.Base g) (hv : Render.Vac 2 g) {w : West.Witness d}
    (hw : w.Perfect θ (shift p) (PRS.face true g)) :
    A c t p g = 0
  mat : A c t p g = 0 → M c p g = 1
  armed : A c t p g = 0 → ∀ k, Armed k (Q c t p g) →
    Armed k ((c.cell (shift p) (geP g)).square c.γ (shift p) c.β c.R)
  transfer : A c t p g = 0 → Transfer p n g (A c t p) (M c p)

/-- Full package at a successful point on the original disk. -/
structure SetPre (o : Shop) (φ : Farm) (s : Shell) : Prop where
  live : c.Live φ.θ s.P (geP s.g)
  inside (z) : z ∈ c.prototype.locus → s.rev.sheet.gap (revT z) < 0
  backed (k) : 600000 ≤ k → k ≤ 7 * φ.θ.S / 10 →
    t.Backed c.γ s.P (c.cell s.P (geP s.g)) k o
  zero : A c t s.p s.g = 0
  lit : Pigment.Ex.Lit φ s (c.u s.P (geP s.g))
    (fun i => t.Y c.γ s.P (c.cell s.P (geP s.g)) (Pi.single i 1))
    (fun i => t.Z c.γ s.P (c.cell s.P (geP s.g)) o (Pi.single i 1))
  bridge (n) : 700000 ≤ n → (Cyc.gauge s.p n).mem s.g →
    ∀ᶠ g in (Cyc.gauge s.p n).around s.g, Bridge c t φ.θ s.p n g

end Mc

class McAPI [SiteCore] : Prop where
  start {d φ s} (h : Heart φ 0.196 s) (hc : IsCd (90 * φ.θ.S / 100 : ℕ) s.g)
    {b : West.Beam d} (hb : b.Valid φ.θ s.P s.rev.g)
    (hl : b.Lights φ s.rev s.P) :
    ∃ c : Config d, ∃ t o, Mc.SetPre c t o φ s

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East
