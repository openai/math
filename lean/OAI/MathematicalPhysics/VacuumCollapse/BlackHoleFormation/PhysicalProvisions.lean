module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.EarlyAPI

/-!
# Inputs to obtain an early setup

This interface doesn't concern variation of inputs in a family; the
`Joint` field of a setup provides the uniformity needed subsequently.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open SmoothBranching
open Filter
open scoped Topology

/-- Agreement needed at the bottom of the pulse. -/
structure Pulse.Ferry.Match (b : Pulse.Ferry) (a : Physical.Hearth) : Prop where
  length : b.R = a.R
  seam : b.v0 = a.b.v
  height : ∀ n, rad n = 1 → b.height b.v0 n = a.b.edge n
  metric : ∀ p ∈ a.b.cut, ∀ᶠ q in 𝓝 p, 0 ≤ Kerr.x q → b.hP.mat q = a.f.a q

namespace Physical

structure Provisions (a : Hearth) (beacon : Law.Beacon) (b : Pulse.Ferry)
    (f : News) (m : V 4 → Mat 4 4) : Prop where
  hearth : a.Valid
  avail : b.Available
  matchAP : b.Match a
  reads : a.Reads b.hP.mat f
  cert : ∃ k, 100 ≤ k ∧ CoreOut.Cert k a.c
  live : beacon.Live a.c
  steep : Law.Steep a.c
  finale : Finale b.R m b.hF
  edge : (stage m).Edge 1 b.f

class Provisions.API : Prop where
  input {a beacon b f m} (h : Provisions a beacon b f m) :
    ∃ u : Setup a beacon b, u.Input f m

class Hearth.FuelAPI : Prop where
  of_cert {k : ℕ} {c : ADS.Star.Core} (hk : 100 ≤ k) (hc : CoreOut.Cert k c)
      (hl : c.lam = 0) : Hearth.Fuel c

end Physical

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
