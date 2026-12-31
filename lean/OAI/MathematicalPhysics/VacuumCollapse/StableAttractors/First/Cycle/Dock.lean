module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleBundle
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Clock
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCert

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle

set_option autoImplicit false

/-!
# Frozen path requirements

Internal milestones:
* `panel`: parameter domain.
* `Crest`: basic geometric conditions open around spherical models.
* `TwinPeaks`: pole settings on a Crest.
* `Dock f`: geometry and averages prescribed on a trail `f`.

Station phase constructs a trail (continuous and usable for slow
cycling; see `Trail`) and a Dock.
-/

open Solve Set Cyl
@[expose] public section

/-- Parameter domain of a trail. -/
def panel : Set Panel := cube ×ˢ Icc 0 1

theorem cube_compact : IsCompact cube := by
  simpa [cube, Metric.closedBall] using isCompact_closedBall (0 : X 4) 1

abbrev rims (g : Pair) (s : Side) := theHorizon s (g s)

/-! ## Geometry along the trail -/
variable [Cut]
structure Steady (g : Pair) : Prop where
  good : Good (4 * Cut.M) g
  horizon (s) : IsHorizon Cut.M s (g s) univ (rims g s)
  periodic (s L) : Periodic (g s) L
  periodic_h (s L) : Periodic (rims g s) L
  attractor (s) : IsAttractor Cut.M s (g s) (rims g s)

structure Crest (g : Pair) (κ : ℝ) : Prop extends Steady g where
  flat : Flat (rims g .inner)
  cones : CenterCones g (rims g)
  reach : Reach g (rims g .inner) (rims g .outer)
  cert (s) : ∃ c, Cert 2 s (g s) univ (rims g s) (simpleCert (rims g s)) c
  freq : Freq (g .outer) (tube 1) (0.004 * κ) (0.01 * κ)
  growth : HorGrowth .outer (g .outer) (rims g .outer) (0.0000001 * κ / Cut.M)

/-- At each point on the first horizon some gas brightness is positive. -/
def Bright (w : Frame) : Prop :=
  ∀ x, gap (rims (toPair w.g) .inner) x = 0 →
    ∃ p ∈ shell 3, 0 < w.b (pun .inner x) p

/-- Positive height margin for second horizon (for fitting the cap). -/
def Raised (g : Pair) (μ : ℝ) : Prop :=
  ∀ x, rad x = 1 → 0.25 + μ < rims g .outer x

/-- Settings: periodic (L=1) pole rays on first horizon. -/
structure PoleSettings (g : GField) (h : Horizon) (μ : ℝ)
    (v : Rates) (south : ℝ) (N S : Orbit) : Prop where
  hyper : HyperPair g 1 h N S
  axisN (t) : N.ang t = X.cons 1 0
  axisS (t) : S.ang t = X.cons (-1) 0
  neg (t) : (Ray.dir (N.p t)).2 0 < -0.9
  lines : ∃ w, Axial g h N w v.b
  redN (t u) : red g N t u = v.κ * (u-t)
  redS (t u) : red g S t u = south * (u-t)
  spin (t u) : spinInc g t u (Ray.dir (N.p t)) = v.ω * (u-t)
  growthN : PoleGrowth g h N (2 * μ)
  growthS : PoleGrowth g h S (2 * μ)

/-- On the seam also require north-south dynamics and escape. -/
def TwinPeaks (g : Pair) (μ : ℝ) (v : Rates) (south : ℝ) (seam : Prop) (n : ℕ) : Prop :=
  ∃ N S, PoleSettings (g .inner) (rims g .inner) μ v south N S ∧
    (seam → NorthSouth (g .inner) 1 (rims g .inner) N S ∧
      Passage.Escape n g (rims g) N.p)

/-- Requirements on one frozen solution. Background rate κ, amplitude μ;
absolute rates v at the north pole and south red rate; stronger at the seam. -/
structure Dialed (w : Frame) (κ μ : ℝ) (v : Rates) (south : ℝ) (seam : Prop)
    (n : ℕ) : Prop where
  crest : Crest (toPair w.g) κ
  bright : Bright w
  raised : Raised (toPair w.g) μ
  poles : TwinPeaks (toPair w.g) μ v south seam n

/-- Rate window tests (for means). -/
structure Accepted (α k : ℝ) (v : Rates) : Prop where
  rates : v.Good α
  ord : v.Ordered
  range : v.κ ∈ Ioo (0.99 * k) (1.01 * k)
  band : |v.s - (k⁻¹ + 1/2)| < 0.1

/-- Exact stationary geometry settings along a trail `f`.
κ is the background rate (of the unperturbed sphere),
μ controls the anisotropic perturbation's amplitude.
Mean north rates hit the target cube; the target, even extrapolated to
twice the cube, is inside the acceptance window. -/
structure Dock [Cut] [Trial] (f : Panel → Frame) where
  κ : ℝ → ℝ
  μ : ℝ → ℝ
  pos (x : ℝ) : 0 < μ x
  meanκ : HasMean κ k
  meanμ : HasMean μ (alpha * k)
  north : Panel → Rates
  south : Panel → ℝ
  meanN (u i) : HasMean (fun y => north (u, y) i) (target u i)
  meanS (u) : HasMean (fun y => south (u, y)) (target u 0 + 0.01 * target u 0 ^ 2)
  geo (z : Panel) : z ∈ panel →
    Dialed (f z) (κ z.2) (μ z.2) (north z) (south z) (z.2 = 0) count
  accepts (u) : ‖u‖ ≤ 2 → Accepted alpha k (target u)
  αpos : 0 < alpha
  αsmall : alpha < 1 / (10^9 * (Cut.M : ℝ))

/-!
## Slow phase
Interface between slow cycles and geometry transfer.
A Melt says that at all centers t we have a twin and brightness
converges to that of the frame prescribed at the frozen label.
-/
structure Matches (w : ℋ Cell) (t : ℋ ℝ) (f : Frame) : Prop where
  twin : Twin w t (toPair f.g)
  bright {x : ℋ (X 4)} {x₀} :
    Cv x x₀ → x₀ ≠ 0 → ∀ p ∈ shell 3,
      Cv (Red.bright w ((Real.exp (-t)) • x) p) (f.b x₀ p)

def Melt (f : Panel → Frame) (u : X 4) (n : ℋ ℕ) (w : ℋ Cell) : Prop :=
  ∀ t : ℋ ℝ, Matches w t (f (u, frozen n t))

structure Aboard (d : ℕ) (f : Panel → Frame)
    (n : ℋ ℕ) (w : ℋ (X 4 → Cell)) : Prop where
  cyclic : Cyclic (d^4) n cube (fun u => (w u).frame)
  closed : Ev (Closed (d^4) n cube (fun u => (w u).frame))
  good : Ev (∀ u ∈ cube, Good d (toPair (w u).g))
  melt {u : ℋ (X 4)} {u₀} :
    Ev (u ∈ cube) → Cv u u₀ → Melt f u₀ n (w u)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle
