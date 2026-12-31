module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Tabs.BinderPassportTabs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Year

/-!
# Probes for the private birth-year crossover

In the last calibration on a private disk, introduce wall tapering
on the C pencils, smell the weather, then adjoin the D-sector.
For the tapering interpolation we pin (`PAx`) dependence on one
spectator in the deep region. At final breadth keep sharp information
through the disk interior; on overlapping shallow bands ask for
axial probes and anisotropic meridian probes. The radial width
varies with depth. These are `PF`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Silo Silo.Tabs

variable [Request] [Design] [Forecast] [Block] [Zoom]

structure Silver where
  y : Year
  ann : Glide.Ann K
  dial : D.Dial K
  /-- Value of `dial.Hdiam` -/
  fee : ℝ

namespace Silver

abbrev zVal : ℝ := s 476.9
abbrev Z : K := mon zVal

def deep (x : K) : Prop :=
  ∃ r : ℝ, 0.3 < r ∧ K.real r * Z ≤ x

variable (b : Silver)

def shore (x : K) : Prop :=
  (∀ r : ℝ, r < 1e6 → K.real r * b.dial.a ≤ x) ∧
    (∀ r : ℝ, 3 < r → x ≤ K.real r * Z)

def price (x : K) : ℝ := Classical.epsilon fun p => ExactPrice p x

def d (x : K) : ℝ := max b.fee (price x)

def xWidth (x : K) : ℝ := max (1.04 * price x) (0.55 * b.fee)

def yWidth (x : K) : ℝ := 0.55 * b.d x

/-- A probing arc in pocket coordinates. No width test on the clock;
longitude measured in absolute units. -/
structure Shape (u : K → KV 4) : Prop where
  arc : Arc u
  shore : b.shore (u 0 2)
  rx {t} : t ∈ delta → High (b.xWidth (u 0 2)) (u t 2 - u 0 2)
  ry {t} : t ∈ delta → High (b.yWidth (u 0 2)) (u t 3 - u 0 3)
  z {t} : t ∈ delta → High 0 (b.ann.pocketUnit * (u t 1 - u 0 1))

abbrev cyl (u : K → KV 4) (a : K → KV 3) : Probe (Fin 3) :=
  ray (fun t => (a t, b.ann.pocketChart (u t)))

def tieZone (X : KV 4) : Prop :=
  ∀ r : ℝ, r < 0.6 → K.real r * b.dial.Hdiam ≤ b.ann.level X

/-- Probe with arbitrary third spectator; the first two stand still. -/
abbrev tie (X : KV 4) (φ ψ : K) (ζ : K → K) : Probe (Fin 3) :=
  ray (fun t => (![φ, ψ, ζ t], X))

abbrev width : ℝ := b.y.x * c 70

def PAx : Weather (Fin 3) :=
  iso b.width ∪ {p | ∃ X φ ψ ζ, b.tieZone X ∧ p = tie X φ ψ ζ}

def PShore (P : Weather (Fin 3)) : Weather (Fin 3) :=
  {p ∈ P | ∀ i ∈ p.scale.dom, deep (b.ann.level (p.visit i).2)} ∪
    {p | ∃ u a, b.Shape u ∧ p = b.cyl u a}

def PF (P : Weather (Fin 3)) : Weather (Fin 3) :=
  iso (1000 * b.width) ∪ b.PShore P

end Silver

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk
