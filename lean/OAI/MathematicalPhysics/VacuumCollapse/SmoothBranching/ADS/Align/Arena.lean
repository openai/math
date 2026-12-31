module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Spark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvasEmpty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.End
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallPol

/-!
# Launch backgrounds

For the AD construction and the past construction we use a pair of
closely related exteriors (cf. SB ADc, ADS exit comparison). This file
collects their basic properties.

* We work in Canvas coordinates `p = (s,x)`, macroscopic units,
  `χ = rad x`. Also core coordinates `(t,y) = p / m`, with `r = rad y`.
* `Arena` has the two exteriors (`cap` for capping, `seed` for inserting
  the branching germ). Also a smooth-through-center comparison `fill`.
  All these are represented by compact metrics; the default clock
  increases towards the physical past.
* `Arena.ext` selects the exterior for each use: capping, seed-past,
  seed-future (the latter reverses the clock).
* `Station` is a comparison on the reciprocal chart (v-inverse radius;
  see `End`). Its normalized jets at scri are for matching the exit
  metric; also it approaches a fixed model (unit Schwarzschild).
* `ArenaAPI`: the contract for `arena`, used after taking the diagonal.
  Exterior solution on the short time slab, with exact edge data. For
  `r` at most polynomial in `1/h`, the exterior matches to a station
  to high accuracy after compactification. For `r` larger, we have a
  near-center expansion in annular jets (fill plus leading mass, near
  the outgoing cone). At launch and beyond in radius, the exterior
  stays close to the fill in ordinary macroscopic coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Filter Canvas Launch
open scoped ContDiff Real Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ## Data -/

inductive Use where
  | cap
  | seed (dir : Pol)
deriving DecidableEq, Fintype

structure Station where
  g : V 4 → Mat 4 4
  W : V 4 → T4 4

structure Arena where
  cap : V 4 → Mat 4 4
  seed : V 4 → Mat 4 4
  fill : V 4 → Mat 4 4
  mass : ℝ
  gauss : V 4 → ℝ
  station : Use → Station

def Arena.ext (a : Arena) : Use → V 4 → Mat 4 4
  | .cap => a.cap
  | .seed .past => a.seed
  | .seed .future => rev a.seed

def Arena.orientedFill (a : Arena) : Use → V 4 → Mat 4 4
  | .seed .future => rev a.fill
  | _ => a.fill

def Arena.orientedGauss (a : Arena) : Use → V 4 → ℝ
  | .seed .future => a.gauss ∘ timeFlip
  | _ => a.gauss

def Use.bottomRadius (u : Use) (δ : ℝ) : ℝ :=
  match u with
  | .cap => 2 - 2 * δ
  | .seed _ => 12000

def corePhysical [Request] [Design] [Moment] (g : V 4 → Mat 4 4) : V 4 → Mat 4 4 :=
  phys m (dilate m g)

def Arena.corePhy [Request] [Design] [Moment] (a : Arena) (u : Use) : V 4 → Mat 4 4 :=
  corePhysical (a.ext u)

class Arenas [Request] [Design] [Scene] where
  δ : ℝ
  ρ : ℝ
  arena : Hy Arena

export Arenas (arena)

/-! ## Station conditions -/

structure Station.Good (ρ : ℝ) (s : Hy Station) : Prop where
  valid {z : Hy (V 4)} : z 0 ≲ 1 → Ev (|v z| < ρ) → Ev (EndValid s.g s.W z)
  limit {z : Hy (V 4)} : z 0 ≲ 1 → Ev (|v z| < ρ) →
    ∃ A : Hy ℝ, A ≺ 1 ∧ AllJetAt .base A (s.g - schwEnd) z

/-- Comparison with physical metric `g` (in core units).
Require negligible difference in end-chart jets where:
* the retarded coordinate is limited;
* `0 < v < ρ`;
* the chart point is near the outgoing cone;
* `1/v` is bounded by a fixed power of `1/h`.
-/
def Station.Matches [Request] [Design] [Scene] (ρ : ℝ) (s : Hy Station)
    (g : Hy (V 4 → Mat 4 4)) : Prop :=
  ∀ {z : Hy (V 4)}, z 0 ≲ 1 → Ev (0 < v z ∧ v z < ρ ∧ |z 0| * v z ≤ 1/10) →
    (v z)⁻¹ ≲[bh] 1 → ∀ k : ℕ, AllJetAt .base (h ^ k) (scriPull g - s.g) z

/-! ## Conventions near launch -/

/-- Window map for annular estimates, centered at `p`. -/
def win (p q : V 4) : V 4 := p + rad (sp p) • q

@[simp] lemma win_zero (p : V 4) : win p 0 = p := by simp [win]

section
variable [Request] [Design] [Moment]

def short : Set (V 4) :=
  {p | |p 0| ≤ 10^6 * r0 ∧ rad (sp p) ≤ π / 2}

def central : Set (V 4) :=
  {p | |p 0| ≤ 10^6 * r0 ∧ rad (sp p) ≤ 10^6 * r0}

/-- Leading mass term for the oriented physical exterior near the cone. -/
def massFront (μ : ℝ) (p : V 4) : Mat 4 4 :=
  (2 * μ * (m / rad (sp p))) • Matrix.vecMulVec (du p) (du p)

/-- Conformal normal condition on the centered physical metric. -/
structure Centered (γ : V 4 → Mat 4 4) (b : V 4 → ℝ) : Prop where
  base : γ 0 = eta 4
  deriv : fderiv ℝ γ 0 = 0
  positive : ∀ p ∈ central, 0 < b p
  smooth : ∀ p ∈ central, ContDiffAt ℝ ∞ b p
  base_b : b 0 = 1
  deriv_b : fderiv ℝ b 0 = 0
  normal : ∀ p ∈ central, γ p *ᵥ p = b p • (eta 4 *ᵥ p)

end

/-! ## Contract -/

/-- Estimates for a single use of the arena. -/
structure Alignment [Request] [Design] [Scene]
    (g f : Hy (V 4 → Mat 4 4)) (b : Hy (V 4 → ℝ)) (μ : Hy ℝ) : Prop where
  fill_basic : Ev (∀ p ∈ short, Basic 1 ∞ f p)
  fill_close {p : Hy (V 4)} : Ev (p ∈ short) →
    AllJetAt .base (M ^ (0.4 : ℝ)) (f - emptyMetric) p
  centered :
    Ev (Centered (phys 1 f) b)
  gauss_cost {p : Hy (V 4)} : Ev (p ∈ central) →
    AllJetAt .base 1 b p
  residual {p : Hy (V 4)} : Ev (p ∈ central) →
    AllJetAt bh m
      (fun q =>
        let γ := phys 1 f
        Coord.ricci γ q + (3 : ℝ) • γ q)
      p

  /-- Macroscopic comparison to fill. -/
  far {p : Hy (V 4)} : Ev (p ∈ short ∧ r0 / 1000 ≤ rad (sp p)) →
    AllJetAt b0 m (g - f) p

  /-- Annular comparison beyond polynomial radii (physical). -/
  annular {p : Hy (V 4)} :
    Ev (p ∈ central ∧ |p 0| ≤ 10^9 * rad (sp p)) →
    m ≺[bh] rad (sp p) →
    AllJetAt bh (m / rad (sp p))
      ((phys 1 g - phys 1 f) ∘ win p) 0

  /-- Expansion in the outgoing sector. -/
  leading {p : Hy (V 4)} :
    Ev (p ∈ central ∧ rad (sp p) / 2 ≤ p 0 ∧ p 0 ≤ 10^9 * rad (sp p)) →
    m ≺[bh] rad (sp p) →
    AllJetAt bh (m + (m / rad (sp p)) ^ 2)
      ((phys 1 g - phys 1 f -
        massFront μ) ∘ win p) 0

class ArenaAPI [Request] [Design] [Scene] [Arenas] : Prop where
  δ_pos : 0 < Arenas.δ
  δ_le : Arenas.δ ≤ 0.01
  ρ_pos : 0 < Arenas.ρ
  ρ_lt : Arenas.ρ < 0.00001
  mass : arena.mass - 1 ≺ 1

  valid (u : Use) :
    Ev (∀ p ∈ short, m * u.bottomRadius Arenas.δ ≤ rad (sp p) → Valid 1 ∞ (arena.ext u) p)
  same_far :
    Ev (∀ p ∈ short, 1 ≤ rad (sp p) → arena.cap =ᶠ[𝓝 p] arena.seed)
  edge_jet (u : Use) :
    Ev (∀ p ∈ short, rad (sp p) = π / 2 → jnorm 2 (arena.ext u - emptyMetric) p = 0)
  normalized (u : Use) : Ev (∀ p ∈ short, Normalized (arena.ext u) p)

  station (u : Use) : Station.Good Arenas.ρ (arena.station u)
  matches_station (u : Use) : Station.Matches Arenas.ρ (arena.station u) (arena.corePhy u)

  alignment (u : Use) :
    Alignment (arena.ext u) (arena.orientedFill u) (arena.orientedGauss u) arena.mass

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align
