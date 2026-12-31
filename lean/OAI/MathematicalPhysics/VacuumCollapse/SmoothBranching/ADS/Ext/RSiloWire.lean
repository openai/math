module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Bus

/-!
# Compact step: central metric fields

Narrow interface to some particularly widely shared fields in a step.
Classes at single step have an implicit configuration, script and token
choice. Their fields take scenario assumptions, including an arrival state
and token, through `Hand`.

Fields over the zoom scalars are genuine functions over those scalars.
Here, a field with domain `K → Cloth K` has as its first argument the
external slow label; this allows the clock work at the first main step. In
many uses it can be held constant in that parameter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc Stage

/-- The final aperture of the directional tests. One
standard for the main iteration and one (slow infinitesimal) for
the private disks. -/
class Aperture [Request] [Design] [Forecast] [Block] where
  eta : ℝ
  pos : 0 < eta
  tiny : eta < 1e-9
  slow : Hy ℝ

class Aperture.Valid [Request] [Design] [Forecast] [Block] [Aperture] : Prop where
  bounds : Ev (1 / (-Real.log d) ≤ Aperture.slow ∧ Aperture.slow ≤ Aperture.eta)
  small (c : ℝ) (pos : 0 < c) : Ev (Aperture.slow ≤ c)

/-- A metric field in compact coordinates (see the arena vocabulary). -/
abbrev Cloth (R : Type) := (Fin 4 → R) → Matrix (Fin 4) (Fin 4) R

namespace Silo

/-- Fixed reference metric field in each lane. Also carries the satellite
exclusion function for the main lane. -/
class Vista [Request] [Design] [Forecast] [Block] where
  venue : Lane → Hy (Cloth ℝ)
  off : Hy ((Fin 4 → ℝ) → ℝ)

variable [Request] [Design] [Forecast] [Block] [Script] [Cast]

/-- Nomination field for the current generation. -/
class NomNow where
  g [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : K → Cloth K

/-- Incoming soft metric. Reconstructed from checkpoint payloads, or
made specially on the first step. -/
class TrayBed where
  g [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : K → Cloth K

/-- Nomination field for the next generation. -/
class NomNext where
  g [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : K → Cloth K

/-- Soft metric after local renewals. -/
class MixBed where
  g [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : K → Cloth K

/-- Metric after the correction pass, before tail work. -/
class LastBed where
  g [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : K → Cloth K

/-- Outgoing soft metric. Slow label no longer needed. -/
class OutBed where
  g [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Cloth K

end Silo

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
