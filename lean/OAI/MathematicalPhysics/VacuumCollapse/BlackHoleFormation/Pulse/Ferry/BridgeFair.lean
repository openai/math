module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry.BridgeFoot

/-!
# Coordinate criterion at the pulse-to-Kerr bridge

`Fair` is intermediate in checking that a Ferry gives the required piece
of spacetime, `Available`. Its requirements are entirely in individual
charts. This includes clocks to rule out paths escaping the two chart
system toward spatial infinity. The P chart uses a weak clock pinch:
`dv` is positive on the future cone except on inward rays, which in
particular lets us sharpen the clock on compact sets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open Kerr

open SmoothBranching

/-- Regularity check in native chart. We express vacuum at unit scale. -/
def unitMetric (h : Lor (flat 4)) (z : V 4) := (x z ^ 2)⁻¹ • h.mat z

structure Fine (h : Lor (flat 4)) (z : V 4) : Prop where
  good : (h.cone z).Good
  cont : ContinuousAt h.cone z
  cd : ContDiffAt ℝ 1 h.mat z
  vacuum : 0 < x z → ContDiffAt ℝ 40 h.mat z ∧ Coord.ricci (unitMetric h) z = 0

def Port (h : Lor (flat 4)) (z : V 4) : Prop :=
  ∀ᶠ y in 𝓝 z, Fine h y

def Rich (h : Lor (flat 4)) (z : V 4) (C : ℝ) : Prop :=
  Port h z ∧ (0 < x z → |Coord.K (unitMetric h) z| ≤ C)

/-- Advanced-coordinate geometry. -/
def Incoming (h : Lor (flat 4)) (z : V 4) : Prop :=
  h.causal z (inward z) ∧
    ∃ L : ℝ, 0 < L ∧ ∀ w, bil (h.mat z) (inward z) w = -(L * w 0)

/-- P side ends at 1 on this clock. -/
def seam (D : ℝ) (z : V 4) := (z 0 - D) * x z

/-- Auxiliary barriers decaying at infinity but temporal toward it
(P: in the advanced tail and positive depth; F: at positive depth). -/
def vanP (D : ℝ) (z : V 4) := x z ^ 4 * (z 0 - D) ^ 3
def vanF (D : ℝ) (z : V 4) := x z ^ 4 * (D - z 0) ^ 3

/-- Past clock in F. -/
def windF (D : ℝ) (z : V 4) := (D - z 0) + (D - z 0)^2 * x z

variable (b : Ferry)

/-- Topology of the slab. -/
structure Basin : Prop extends b.Change where
  start : b.v0 < 0
  lag {z} : b.v0 ≤ z 0 → x z < 2 → ContinuousAt b.lag z
  wide {v n} : b.v0 ≤ v → rad n = 1 → b.height v n ∈ Ioo 0.4 0.6
  edge {n} : rad n = 1 → b.f n ∈ Ioo 0 wallX
  profile {z} : z ∈ strip → z 0 = 0 →
    (0 ≤ b.lag (b.toP z) ↔ x z ≤ b.f (ang z)) ∧
    (b.lag (b.toP z) = 0 ↔ x z = b.f (ang z))
  advanced {z} : z ∈ strip → z 0 < b.toP z 0
  retarded_lim {z} : x z = 0 → Tendsto (fun y => b.toF y 0) (𝓝[strip] z) atBot
  advanced_lim {z} : x z = 0 → Tendsto (fun y => b.toP y 0) (𝓝[strip] z) atTop

def laneP (D : ℝ) := {z ∈ b.earlyP | seam D z ≤ 1}
def laneF (D : ℝ) := {z ∈ b.earlyF | x z = 0 ∨ 1 ≤ seam D (b.toP z)}

structure Fair (D : ℝ) : Prop extends b.Basin, b.Guides where
  length : 0 < b.R

  -- Full metric overlap, with only a native-chart check of regularity.
  agree {z} : z ∈ strip → b.hP.cone z = (b.hF.pullback (flat 4) b.toF).cone z
  native {z} : z ∈ b.earlyP →
    Rich b.hP z (b.R^4 * b.Kmax) ∨
      (z ∈ strip ∧ Rich b.hF (b.toF z) (b.R^4 * b.Kmax))
  late {z} : z ∈ deck ∨ x z = 0 → Port b.hF z

  -- At the faces.
  clock {z} : z ∈ deck → z 0 = 0 → b.hF.TemporalAt (fun y => y 0) z
  smooth {z} : z ∈ b.minus → ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ b.hP.mat y
  past {z} : z ∈ b.minus → ∀ᶠ y in 𝓝 z, x y = 0 → WeakAt b.hP x y

  -- The lanes.
  large : 10 ≤ D
  inlet {z} : z ∈ b.laneP D → Incoming b.hP z
  seam_now {z} : z ∈ b.earlyP → seam D z = 1 → b.hP.TemporalAt (seam D) z
  seam_late {z} : x z = 0 → ∀ᶠ y in 𝓝[strip] z, 1 < seam D (b.toP y)
  vanishingP : ∃ T, ∀ z ∈ b.laneP D, T < z 0 → 0 < x z → b.hP.TemporalAt (vanP D) z
  widthF {z} : z ∈ b.laneF D → (D - z 0) * x z < 2
  deep {z} : z ∈ b.laneF D → b.hF.reverse.TemporalAt (windF D) z
  vanishingF {z} : z ∈ b.laneF D → 0 < x z → b.hF.reverse.TemporalAt (vanF D) z

class FairAPI : Prop where
  available {b : Ferry} {D} : b.Fair D → b.Available

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry
