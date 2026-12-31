module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow.Rays
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Net
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Belt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge.Outlook

/-!
# Core optics certificate

Use all private disk headings of both year parities, with an
approximate null phase through inner ray corridors. At installation
of the reference metric (venue), an exact calculation through the
ring will supply the certificate; here we specify its interface.

Like ADS tprivate, this allows large second derivatives of the metric,
and is designed to keep only simple real-variable tests for late
steps. We include a margin in estimates and room in the footprints,
as the transfer and subsequent use can eat some margin.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Glide Stage Silo Bow
open scoped Matrix

/-- A seat labels the geometry of a disk heading (can use either parity). -/
structure Seat [Request] [Design] [Zoom] where
  belt : Belt
  cell : Year.Cell

namespace Seat
variable [Request] [Design] [Block] [Ridge] [Loop] [Zoom] (d : Seat)

def axis : Net.Axis K := (Net.axis d.cell).k
def time (U : Space K) : K := d.belt.len * K.real (√3) * U 0
def az (U : Space K) : K := d.belt.len / 3 * U 1
def mer (U : Space K) : KV 2 := d.axis.mat *ᵥ bot2 U
def rot : Square K := diag2 1 d.axis.mat
def map (U : Space K) : Space K := d.belt.send (d.time U) (d.az U) (d.mer U)

def frame (U : Space K) : Square K :=
  d.belt.frame (d.time U) (d.az U) (d.mer U) * d.rot

def metric (g : Metric K) (U : Space K) : Square K :=
  (d.frame U)ᵀ * g (d.map U) * d.frame U

def radius : K := d.belt.mag.ε / K.real (Loop.L d.belt.lane)

def mount [Forecast] [Net] (odd : Bool) : Mount K where
  inner := Net.inner d.cell
  ℓ := d.radius
  b := K.real (Net.pitch odd d.cell)

end Seat

variable [Request] [Design] [Block]

/-- Corrector estimates in an inner corridor. -/
structure Calm (m : Mount K) (γ : Metric K) (f : Space K → K) (U : Space K) : Prop where
  shift : Price (0.62*hVal) (grad f U)
  deriv (i) : Price (0.62*hVal) (Bow.pd i (grad f) U)
  second (i j) : Price (-0.36*hVal) (Bow.pd i (Bow.pd j (grad f)) U)
  error : Price (0.62*hVal) (m.residual γ f U)
  error_deriv (i) : Price (0.62*hVal) (Bow.pd i (m.residual γ f) U)
  error_second (i j) : Price (0.62*hVal) (Bow.pd i (Bow.pd j (m.residual γ f)) U)

/-- Flat bounds and corrector for a mount. -/
structure Kino (m : Mount K) (γ : Metric K) : Prop where
  metric {U} : mer U ≤ 3.6 → Price (0.62*hVal) (γ U - keta 4)
  deriv {U} : mer U ≤ 3.6 → ∀ i, Price (0.62*hVal) (Bow.pd i γ U)
  second {U} : mer U ≤ 3.6 → ∀ i j, Price (-0.36*hVal) (Bow.pd i (Bow.pd j γ) U)
  outer {U} : mer U ≤ 3.6 → 1.25 * m.ℓ ≤ |U 3| →
    ∀ i j, Price (0.62*hVal) (Bow.pd i (Bow.pd j γ) U)
  inner : m.inner = true → ∃ f, UniformZ (s 476) f ∧ Price (0.62*hVal) f ∧
    ∀ U, mer U ≤ 3.6 → |U 3| ≤ 0.61 * m.ℓ → Calm m γ f U

variable [Forecast] [Ridge] [Loop] [Vista] [Net]

class KinoTheory : Prop where
  here (d : Seat) : d.belt.lane ≠ .main → d.belt.mag = .base → ∀ odd,
    Kino (d.mount odd) (d.metric (Bridge.venue d.belt.lane))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk
