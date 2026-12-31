module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastLaunchScales
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBuilderPiece

/-!
# Choosing the initial cut, sharp sizes and early agreements

Cf. ADS synthesis and twojet; SB ADb3–4. Here is the input/output statement.
We're near the terminal time of the long reversal.

* Input pump close to empty, including a curvature witness near the end.
* The cut works for **any** solution on the reversal region, crudely C⁰-close
  to empty, and close to the pump with many jets on just a terminal slab
  (to a fixed power of the core scale). Include a small adjustment of marking,
  such as small boosts. We give it an initial slice and a gauge. These choices
  are bundled with the cut.
* Sharp sizes and clock estimates if we also have charge estimates. Now relative
  to this reference, any solution as above gives the superpolynomial agreement
  conclusions, and robustly (entire neighborhood). For both of these we refer
  to the greatest developments of these initial data.
* And we can see all the way back to launch (`lens`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Camera

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Ultra Years
open scoped ContDiff Real Matrix Matrix.Norms.Elementwise

/-- Solution on a slab containing the cut.
Coordinates are still the reversal coordinates (first variable increases into
the physical past). Marking and time orientation are **final**. `b` describes
an additional small boost (inverse change of marking), as a displacement on
the cylinder in ambient (`cylMap`) coordinates. -/
structure Exposure where
  W : Wall (flat 4)
  D : Set (V 4)
  b : V 4 → V 4

/-- The cut time (reversal coordinates), and assignments
of a comparison gauge and an initial slice. -/
structure Cut where
  t : ℝ
  a : Exposure → Rep
  σ : Exposure → V 3 → V 4

variable [Request] [Design]

/-- For input estimates only. -/
abbrev cost := Request.k + 20

section
variable [Moment] [Tempo]

def band := Icc ((1 - gam/10) * fullT) (fullT + 100)

def slab : Set (V 4) := {p ∈ tube | p 0 ∈ band}

/-- The whole reversal region; `slab` is the smaller comparison region. -/
def reel : Set (V 4) := {p ∈ tube | p 0 ∈ Icc (r0-r2/2) (fullT+100)}

def seamBand : Set (V 4) := {p ∈ tube | |p 0 - r0| ≤ r2/50}

def cutInterval := Icc (fullT - 100) fullT

/-- Early-time comparison length. -/
def early := gam * fullT / 100

def Cut.scale (c : Cut) (y : Exposure) (ref : Universe) (T : ℝ) : Scale :=
  ⟨ref, c.a y, T, early, m⟩

/-- Tolerance for pump estimates. -/
def tol := √M * d ^ (-(S 550 : ℝ))

/-- Tolerance for Exposure estimates. -/
def err := m ^ (0.01 : ℝ)

/-- Curvature signal in a cube. -/
def Signal (u : ℝ) (g : Rep) : Prop :=
  ∃ p : V 4, ∃ i j k l : Fin 4,
    ∀ x ∈ Metric.closedBall p (u ^ (1.2 : ℝ)),
      sp x ⬝ᵥ sp x ≤ 1 / 4 ∧ x 0 ∈ cutInterval ∧
        √M * u ^ (-2.3 : ℝ) ≤ Coord.weyl g x i j k l

/-- Pump solution or approximation, and data for marking the slab.
Start with rigid marking in terms of `α` (time scale) and `R` (rotation).
The `shift` field allows the marking map to deviate from that ansatz by
a small displacement in reversal coordinates. Compare two exposures:
`shift` (and the rigid mapping) is common to both, unlike `b` which has
a more stringent smallness requirement.

We need no field equations on the pump in this argument. -/
structure Setup where
  g : Rep
  α : ℝ
  R : ℝ → Mat 3 3
  shift : V 4 → V 4

structure Input (u : ℝ) (a : Setup) : Prop where
  slow : sigma ∈ Icc (M * u ^ (-0.7 : ℝ)) (M * u ^ (-1.3 : ℝ))
  smooth : ∀ p ∈ tube, ContDiffAt ℝ cost a.g p
  close : ∀ p ∈ tube, jnorm cost (a.g - bg) p ≤ tol
  bright : Signal u a.g
  rate : |a.α - 1| ≤ tol
  rot : ∀ t, (a.R t)ᵀ * a.R t = 1
  rot_smooth : ∀ t, ContDiffAt ℝ ∞ a.R t
  rot_slow : ∀ t, jnorm cost (fun s => a.R s - a.R t) t ≤ tol
  shift_small (q : cyl) : jnorm cost a.shift (cylMap q) ≤ tol
  shift_smooth (q : cyl) : ContDiffAt ℝ ∞ a.shift (cylMap q)
  shift_sphere (q : cyl) :
    let p := cylMap q + a.shift (cylMap q)
    sp p ⬝ᵥ sp p = 1

/-- Validity of an exposure (at cut `t`). -/
structure Exposure.Valid (y : Exposure) (a : Setup)
    (t : ℝ) : Prop where
  solution : y.W.Local ∞ y.D
  defining : y.W.Ω = defZ
  extent : reel ⊆ y.D
  past : ∀ p ∈ reel, y.W.h.time p (tx (-1) 0)
  crude : ∀ p ∈ reel, ‖y.W.h.mat p - bg p‖ ≤ d
  close : ∀ p ∈ slab, jnorm cost (y.W.h.mat - a.g) p ≤ err
  small (q : cyl) : jnorm cost y.b (cylMap q) ≤ err
  smooth (q : cyl) : ContDiffAt ℝ ∞ y.b (cylMap q)
  sphere (q : cyl) :
    let p := cylMap q + y.b (cylMap q)
    sp p ⬝ᵥ sp p = 1
  marked (q : cyl) :
    let p := cylMap q + y.b (cylMap q)
    let s := t - p 0 / a.α
    let y₀ := tx s ((a.R s)ᵀ *ᵥ sp p)
    let y₁ := y₀ + a.shift y₀
    y.W.mark y₁ = q

structure Cut.Success (c : Cut) (u : ℝ) (a : Setup) : Prop where
  time : c.t ∈ cutInterval
  slice (y : Exposure) : y.Valid a c.t →
    y.W.Slice y.D (c.σ y) ∧
    (∀ x ∈ disk, c.σ y x ∈ slab ∧ |c.σ y x 0 - c.t| ≤ 1)
  sync (y : Exposure) (ref : Universe) (T : ℝ) :
    y.Valid a c.t → ref.MG → ref.data = y.W.data (c.σ y) →
    T ∈ Icc (fullT/2) (2 * fullT) →
    |ref.data.charges.1| ∈ Icc (M * h) (M * u ^ (-0.4 : ℝ)) →
    (c.scale y ref T).Good Request.k ∧
      ∀ z : Exposure, z.Valid a c.t →
        (c.scale y ref T).Zone Request.k (z.W.data (c.σ z))
  /-- The same comparison gauge reaches through to launch, with C⁰ control;
  the reversal-coordinate launch seam copies in at times very close to `T`. -/
  lens (y : Exposure) (ref : Universe) :
    let T := a.α * c.t - r0
    y.Valid a c.t → ref.MG → ref.data = y.W.data (c.σ y) →
    ∃ δ ∈ Ioc 0 (Scale.tol Request.k),
      ref.Match (T+δ) (c.a y) ∧
      (∀ p ∈ earlySlab (T+δ), ‖c.a y p - bg p‖ ≤ Scale.tol Request.k) ∧
      ∃ f, y.W.Copy (c.a y).wall ∞ seamBand f ∧
        MapsTo f seamBand {p ∈ tube | |p 0 - T| ≤ δ}

end

/-- Find a successful cut. -/
class API [Scene] [Pace] : Prop where
  choose (B : ℝ) (hB : 1 ≤ B) :
    Ev (∀ a, Input (d ^ B) a → ∃ c : Cut, c.Success (d ^ B) a)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Camera
