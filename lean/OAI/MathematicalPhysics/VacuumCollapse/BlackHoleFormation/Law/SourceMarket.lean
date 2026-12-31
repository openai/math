module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Star.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphSpeed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManTendsMetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Price of the next echo

VI §§IU2, IG. Chamber-side interface; no dependence on the randomization.
Trace a would-be escapement through E toward the singularity.
`price` is defined along the exact horizon generator and measures growth in
required radial clearance from that horizon. We work in radial height
(SB `Graph.Speed`); if `q = -gap`, then to first order its maximum
causal rate of change is `alpha * q`. Price going backwards is therefore
the integral of `alpha` with **backwards** endpoints. (Equivalently it
measures forward frequency gain in conormal units; see also Soundings.)

The useful scale separation: the price for a step is large positive while
angular motion expands errors quietly. We need only impose this near one
generator of interest (the contact address).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Filter Set
open SmoothBranching.World
open scoped Matrix.Norms.Elementwise
open SmoothBranching.ADS.Star (Core)

/-- Step along generators `t` to `s`. -/
def traceAngle (c : Core) (t s : ℝ) (x : V 3) : V 3 :=
  c.h.flow (s, c.h.label (t, x))

/-- Infinitesimal forward height rate. -/
def rate (c : Core) (t : ℝ) (x : V 3) : ℝ :=
  Graph.alpha c.ge (c.h.toRadGraph.jet (t, x))

def price (c : Core) (t s : ℝ) (x : V 3) : ℝ :=
  ∫ u in t..s, rate c u (traceAngle c t u x)

def seam (c : Core) (n : ℕ) : ℝ := -(n * c.T)

/-- Total log price after `n` steps towards the tip. -/
def bill (c : Core) (z : V 3) (n : ℕ) : ℝ := price c 0 (seam c n) z

/-- Physical length scale on seam `n`. -/
def unit (ρ : ℝ) (c : Core) (n : ℕ) : ℝ := Real.exp (ρ * seam c n)

def gWin (ρ : ℝ) (c : Core) (n : ℕ) : V 4 → Mat 4 4 :=
  Coord.window c.ge (seam c n) (unit ρ c n)

def rWin (c : Core) (n : ℕ) (q : ℝ × V 3) : ℝ :=
  c.h.r (seam c n + q.1, q.2)

/-- Translated-window limit of E fields (using constant rescaling).
No identifying equations of limit needed for chamber transmission, just
precompactness with strict room. -/
structure EView (ρ : ℝ) (c : Core) (g : V 4 → Mat 4 4) (r : ℝ × V 3 → ℝ) : Prop where
  metric (p : V 4) (hp : sp p ∈ annulus) : TendsCAt 2 atTop (gWin ρ c) g p
  sliced (p : V 4) (hp : sp p ∈ annulus) : Sliced (g p)
  radius (q : ℝ × V 3) (hq : rad q.2 = 1) : TendsCAt 2 atTop (rWin c) r q
  room (q : ℝ × V 3) (hq : rad q.2 = 1) : r q ∈ Ioo rim stop

open scoped Topology

structure Market (ρ : ℝ) (c : Core) : Prop where
  pos : 0 < c.T
  horizon : c.h.Basic 3 (Iic 0)
  null : c.h.Null c.ge (Iic 0)
  reg (p : V 4) (ht : p 0 ≤ 0) :
    ContDiffAt ℝ 2 c.ge p ∧ ∀ᶠ q in 𝓝 p, Sliced (c.ge q)
  brief : c.h.BriefPast c.ge (Iic 0)
  view : ∃ g r, EView ρ c g r

/-- Long-seam step control around this label. -/
structure Premium (c : Core) (z : V 3) : Prop where
  rad : rad z = 1
  step : ∃ μ > 0, ∃ C > 0, ∃ ε > 0, ∀ᶠ n in atTop,
    let t := seam c n
    let s := seam c (n + 1)
    let a := traceAngle c 0 t z
    price c t s a ∈ Icc (3 * μ) C ∧
    ∀ x : V 3, SmoothBranching.rad x = 1 → dist x a < ε →
      dist (traceAngle c t s x) (traceAngle c t s a) ≤ Real.exp (price c t s a / 3) * dist x a ∧
      |price c t s x - price c t s a| ≤ C * dist x a

open scoped Matrix

/-- That the total price really measures log frequency gain.
At time `t`, the null generator is lifted to a future Hamilton trajectory
with spacetime covector `k t`. It is conormal to the graph (defined here by
`gap = radius − graph radius`); its frequency measured as absolute coefficient
of `d gap` is `exp(-price)`. Thus the price is the forward log frequency gain
from that time to time zero. Equations in calendar time; use the momentum
convention "velocity lowered". -/
def Soundings (c : Core) : Prop :=
  ∀ z, rad z = 1 →
    let x (t : ℝ) := c.h.cyl (t, z)
    let h p := (c.ge p)⁻¹
    ∃ k : ℝ → V 4, ∀ t ≤ 0,
      let q := x t
      let v := h q *ᵥ k t
      bil (h q) (k t) (k t) = 0 ∧
      0 < v 0 ∧
      HasDerivAt x ((v 0)⁻¹ • v) t ∧
      HasDerivAt k (fun i => -bil (pd i h q) (k t) (k t) / (2 * v 0)) t ∧
      ∀ w, k t ⬝ᵥ w = Real.exp (-price c 0 t z) * (-fderiv ℝ c.h.gap q w)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law
