module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyRotation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs

/-!
# The yard metric (for the long reversal)

Shared definitions and contract. Compare ADS Y setup, in particular
the gauge aligning the marked ray sheets.

* We use stereographic disk coordinates and compact representatives
  (`Rep`), with time increasing towards the **past**. For optics
  and the tractor formalism we also use the canonical frame on the
  whole spatial sphere.
* `Yard.g`: pump metric in a gauge with exact empty ray sheets.
  Vertex boxes are in a conformal Gauss gauge.
* `Yard.circle`: the same on the time circle. Beyond the required
  time range we cut off, preserving the exact sheets.
* `Yard.shadow`: an auxiliary vacuum AdS background for comparison
  of traces at the wall.
* `Yard.psi`, `Yard.scale`: compact change of gauge to the laboratory
  metric, on reversing time in that metric.
* `Yard.sky`, `Yard.dome`: long and circle metrics mirrored across
  the wall. These are C²; by contrast, `framed` uses smooth extension
  (without mirroring); that is used when building a phase.

`YardOK` includes quantitative exact geometry and error bounds. More
contracts (optical properties and how this is obtained from the
laboratory metric) separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra
open scoped Real Matrix Matrix.Norms.Elementwise ContDiff

/-- Geometry for the long reversal. -/
class Yard [Request] [Design] [Scene] where
  /-- Long metric on the line. -/
  g : Hy Rep
  /-- Metric extended on the circle. -/
  circle : Hy Rep
  shadow : Hy Rep
  /-- Vacuum residual of the long metric. -/
  resid : Hy Rep
  /-- Map to laboratory coordinates, both clocks past-pointing. -/
  psi : Hy (V 4 → V 4)
  psiInv : Hy (V 4 → V 4)
  /-- Factor for compact change of gauge: new defining function
  divided by old (`z/(z∘psi)`). -/
  scale : Hy (V 4 → ℝ)

/-! ## Frame conventions -/

/-- Components in the canonical frame of a disk tensor. At the
south pole set equal to the empty compact metric. -/
def framed (g : Rep) (p : ESU) : Mat 4 4 :=
  if ESU.z p = -1 then ESU.eta
  else pull (g (ESU.stereo p)) (jac ESU (flat 4) ESU.stereo p * ESU.frame p)

/-- Mirror extension. -/
def doubleAcross (g : ESU → Mat 4 4) (p : ESU) : Mat 4 4 :=
  if 0 ≤ ESU.z p then g p else pull (g (ESU.mirror p)) (ESU.mirrorRot p)

/-- Components in frame after mirror extension. -/
def doubled (g : Rep) : ESU → Mat 4 4 := doubleAcross (framed g)

namespace Yard

section

variable [Request] [Design] [Scene] [Yard] [UIdx]

def sky : ESU → Mat 4 4 := doubled Yard.g
def dome : ESU → Mat 4 4 := doubled Yard.circle

/-- Pullback under the change of gauge, for compact representatives. -/
def act (h : Rep) (x : V 4) : Mat 4 4 :=
  Yard.scale x ^ 2 • pull (h (Yard.psi x)) (jacmat Yard.psi x)

end

/-! ## Metric conditions -/

/-- Physical representative in the interior. -/
def bulk (s : Rep) (x : V 4) : Mat 4 4 := (defZ x ^ 2)⁻¹ • s x

def Solves (s r : Rep) (x : V 4) : Prop :=
  Coord.ricci (bulk s) x + (3 : ℝ) • bulk s x = defZ x ^ 2 • r x

/-- The conormals to the family of empty sheets are null. -/
def Sheets (f : ESU → Mat 4 4) : Prop :=
  ∀ (t : ℝ) (n : S2) (q : S3), q = S3.polar t n ∨ q = -S3.polar t n →
    bil (f (t, q))⁻¹ (tx (-1) n.1) (tx (-1) n.1) = 0

def dz (x : V 4) : V 4 := fun i => pd i defZ x

/-- Spatial inversion in disk coordinates. -/
def flip (x : V 4) : V 4 := tx (x 0) (-sp x)

structure Nice (s : Rep) : Prop where
  smooth : ContDiff ℝ ∞ s
  sliced : ∀ x, Sliced (s x)
  south : ∀ x, defZ x ≤ -0.4 → s x = bg x
  flip : ∀ x, pull (s (flip x)) (-eta 4) = s x
  smooth_frame : Cm ESU ∞ (framed s)
  sliced_frame : ∀ p, Sliced (framed s p)
  inversion : ∀ p, pull (framed s (ESU.inversion p)) (ESU.mirrorRot p) = framed s p

structure Aligned (s : Rep) : Prop extends Nice s where
  wall : ∀ x, defZ x = 0 → bil (s x)⁻¹ (dz x) (dz x) = 1
  mirror : ∀ p, pull (doubled s (ESU.mirror p)) (ESU.mirrorRot p) = doubled s p
  opposite : ∀ p, doubled s (ESU.opposite p) = doubled s p
  cd_double : Cm ESU 2 (doubled s)
  sheets : Sheets (framed s)
  sheets_double : Sheets (doubled s)

/-- Conversion from polar (exponential) coordinates to disk. -/
def toDisk (x : V 4) : V 4 := ESU.stereo (ESU.exp x)

/-- The same metric in polar coordinates. -/
def polar (s : Rep) (x : V 4) : Mat 4 4 :=
  pull (s (toDisk x)) (jacmat toDisk x)

/-- Conformal Gauss gauge in vertex box. -/
def Gauss (s : Rep) (a : V 4 → ℝ) (t : ℝ) : Prop :=
  ∀ x : V 4, |x 0| ≤ 1 / 5 → rad (sp x) ≤ 1 / 5 →
    let y := x + tx t 0
    polar s y *ᵥ x = a (toDisk y) ^ 2 • (eta 4 *ᵥ x)

/-! ## Active range -/

variable [Request] [Design]

def reach [Moment] : ℝ := 5 / m

def span [Moment] : ℝ := M ^ (-1.005 : ℝ)

/-- Vertex times. -/
def time (k : ℤ) : ℝ := (k : ℝ) * π

variable [Scene] [Yard]

/-- Exact metric geometry on the line and on the time circle. -/
structure Setup [UIdx] : Prop where
  long : Aligned g
  circ : Aligned circle
  periodic (x : V 4) : circle (x + tx Years.Yperiod 0) = circle x
  agrees (x : V 4) : |x 0| ≤ span → circle x = g x
  gauss (k : ℤ) : |time k| ≤ reach → Gauss g scale (time k)
  smooth_resid (x : V 4) : |x 0| ≤ reach → 0 ≤ defZ x → ContDiffAt ℝ ∞ resid x
  solves (x : V 4) : |x 0| ≤ reach → 0 < defZ x → Solves g resid x
  shadow_nice : Nice shadow
  shadow_solves (x : V 4) : |x 0| ≤ reach → 0 < defZ x → Solves shadow 0 x
  shadow_weyl (x : V 4) : |x 0| ≤ reach → 0 ≤ defZ x → Coord.weyl shadow x = 0
  shadow_wall (x : V 4) : |x 0| ≤ reach → defZ x = 0 → shadow x = g x

structure Gauge [UIdx] : Prop where
  smooth : ContDiff ℝ ∞ psi
  smooth_inv : ContDiff ℝ ∞ psiInv
  left_inv : Function.LeftInverse psiInv psi
  right_inv : Function.RightInverse psiInv psi
  flips (x : V 4) : psi (flip x) = flip (psi x)
  smooth_scale : ContDiff ℝ ∞ scale
  scale_pos (x : V 4) : 0 < scale x
  scale_flip (x : V 4) : scale (flip x) = scale x
  ratio (x : V 4) : defZ x = scale x * defZ (psi x)

/-! ## Size conditions -/

/-- Small globally, also nearly 2π-periodic in the indicated range. -/
structure Small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Hy (V 4 → E)) (T : Hy ℝ) : Prop where
  bound (j : ℕ) : ∃ b : ℝ, Ev (∀ x, jnorm j f x ≤ √M * d ^ (-b))
  delta (j : ℕ) : Ev (∀ x : V 4, |x 0| ≤ T →
    jnorm j (fun y => f (y + tx (2 * π) 0) - f y) x ≤ M ^ (1.25 : ℝ))

/-- Small relative to empty, also recording the size in frame components. -/
structure Close (s : Hy Rep) (T : Hy ℝ) : Prop where
  small : Small (s - bg) T
  in_frame (is : List (Fin 4)) : ∃ b : ℝ, Ev (∀ p,
    ‖Ederivs is (fun q => framed s q - ESU.eta) p‖ ≤ √M * d ^ (-b))

end Yard

open Yard

variable [Request] [Design] [Scene] [Yard]

/-- Gauge and metric conditions. -/
class YardOK : Prop where
  setup : Ev Yard.Setup
  gauge : Ev Yard.Gauge
  long : Yard.Close Yard.g reach
  circ : Yard.Close Yard.circle span
  shadow : Yard.Close Yard.shadow reach
  small : Yard.Small (psi - id) reach
  small_inv : Yard.Small (psiInv - id) reach
  small_scale : Yard.Small (Yard.scale - 1) reach
  negligible (j k : ℕ) : Ev (∀ x : V 4, |x 0| ≤ reach → 0 ≤ defZ x →
    jnorm j resid x ≤ m ^ k)

/-- Relation of the yard metric to the laboratory metric, both taken
in past time. They agree up to the change of gauge and negligible
error. Moreover on a wall collar they agree exactly. -/
structure Yard.TracksPast (lab : Hy Rep) : Prop where
  collar : Ev (∀ x : V 4, |x 0| ≤ reach → 0 ≤ defZ x → defZ x ≤ 0.1 →
    Yard.g x = Yard.act lab x)
  negligible (j k : ℕ) : Ev (∀ x : V 4, |x 0| ≤ reach → 0 ≤ defZ x →
    jnorm j (Yard.g - Yard.act lab) x ≤ m ^ k)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
