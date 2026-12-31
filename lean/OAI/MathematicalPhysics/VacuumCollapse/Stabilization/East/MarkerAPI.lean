module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.Config
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.EastBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Cyc.Cyc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeSmooth
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Marker guide

Besides optical meters, the **forward** calibration carries an expanding-side
period matrix target, as in Ho4 (ll.40732ff) of manuscript IV. This is to preserve
a large semisimple neutral group, with nondegeneration of its quadratic
obstruction in preparation for the final splitting. Here's how we measure it
as a function of metric alone (plus parameters held fixed). We use fixed
coordinates, and one and the same meter, even through period increases.

k in regularity conditions is unrelated to dimensions.

## Measuring

* `Config d`: parameters, including a `prototype` of the hyperbolic gauge
  setup. Sound (`Spec.Sound`) equipment has no allocator and has smooth
  prototype with the usual timing, support and regularity. It also carries
  a `Capture`, explained below. We don't need any consistency with the
  gauge being used to construct or vary the spacetime.
* Input g: the 4×4 matrix of the metric after stripping off the exponential
  conformal factor. Use it only on the closed chamber
  `eastWindow`: spatial R ≥ .123 including the E center. For actual
  measurements g is time-periodic with period P. Extend to all of the
  torus with `Bank.load`; a Seeley extension so working in any regularity.
  For calculus, we even accommodate non-periodic input, in which case
  this includes first folding in time.
* Encode pointwise into reduced variables, with saturation outside a good
  set, by a fixed smooth capture map `snap`. This ensures our field
  u has range admissible for a common hyperbolic clip γ on the entire
  torus; no need for a Lorentzian extension theorem. Shrink to where
  no saturation takes place in the chamber (`Spec.Clear`, hence encoding
  the input exactly in the periodic case). For any compact family of sliced
  metrics we can arrange the capture initially (`Capture.exists_sharp`).
* Rebase the prototype for this u (`Spec.setup`): change the zeroth order
  target of the gauge by minus the gauge defect, ensuring C(u)=0.
  Despite feedback, this target change acts additively on the defect; we
  do not touch the channels. The operation is smooth, losing derivatives
  (`Ha.RebaseAPI`). It's also available in I. It preserves stable
  backgrounds where C already vanishes on the chamber (also `RebaseAPI`).
* We have now specified a station and can read its spectral data for metric
  perturbations at fixed gauge setup, with zero inflow (`shop`: perturbations
  supported in R ≥ .130). `Config.Live`: sound, clear, and everything
  working. More precisely:
  - `Base`: regularity and geometry of the station, damping certificate
    and slow frequency growth. In the scale range for essential spectral
    decay despite derivative costs. These background conditions persist
    even with just low convergence.
  - `Stable`: also armor, i.e. depletion for the auxiliaries C and X
    at rate −4. Does **not** ask for depletion for the metric equation!
  - `Frame`: fixed choice of rate cut β at gap here. For marking we
    allow any −.1 ≤ β < 0 (no need for the more negative cuts/rate
    estimates in Ho4.2). A fixed phase reader is bijective on the high
    spectral space (`Return.past`) and provides coordinates.
* `Config.mat`: action of the metric return there. This is the marked
  quantity. Target identity. `Config.square`: we also track the quadratic
  variation projected back to this space.
* These measurements work off-shell; the derivatives for the action and
  square are as specified by our linearization and quadratic recoil
  formulas — i.e., for the chosen reduced residual with the background
  residual subtracted, setup fixed *after* rebasing. No need to match a
  particular off-shell convention in the paper.

## Continuity

No period constraint needed on input for the marker theory here.
We work through cyclic gauges **after** loading, isolating the cost of
passing from the window. Apply station stability (`BaseAPI`, `Return.API`),
and square theory (`Square.API`) for smooth dependence (to fixed finite
order) of the matrix and square on the dial — field and local settings —
as the rest of the setup isn't changing. We obtain:

* `MarkerAPI`: full high convergence of station inputs for metrics
  converging on the window with 100 spare orders. At the standard station
  level k=600000, persistence of liveness, continuity of square and matrix.
  On plots (joint convergence with derivatives up to 600100), matrix
  convergence with derivatives (through order 6, for calibration).
* On cylinders: dial smoothness on cylindrical input.
* In endgame: estimates on decoded input, for use at splitting.
* Also included: the radial barrier (see `DefenseProof`).

## Licensing

`Config.policy`: When preserving the center, maintain `Config.Holds`:
live, matrix at identity, channels inside the horizon, square injective
on the symmetric square of some sufficiently large plane (`Armed`).
Use just this matrix marker (minus identity, in flat coordinates) as
an east device in calibration. `LicenseAPI`: this strategy satisfies
the policy laws, i.e.,

* The basic ones (`PolicyLicense`). E.g. device regularity; automatic
  preservation at device zeros in strong moves by continuity; validity
  on repetition, where the derivative of the matrix marker, and the
  square itself, get multiplied by the repetition number.
* `Fireproof`: even in laser moves this strategy is protected, indeed
  the marked quantity is identical on a slow proxy (so solve there!).
  As in Ho4.2: apply ordinary continuity to the proxy, use low convergence
  for the background properties on the actual station, exploit agreement
  on a neighborhood of the closed inside of the horizon, transfer all
  whole-line modes and the neutral square by causal support. See
  `DefenseProof` for this transfer with details on the variant for
  the square; `LicenseProof` for applying it here.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Micro Stabilization.Branching.Micro
open scoped Topology ContDiff ENat Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

open SmoothBranching.Bichar SmoothBranching.Stab Stabilization.Branching.Stab Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor

/-- Regularity automatically obtained at a given input level. -/
structure Spec.Regular (c : Spec) (P : ℝ) (k : ℕ) (g : Met) : Prop where
  ready : Ready c.γ univ (c.u P g)
  profile : Profile k (c.u P g)
  periodic : Function.Periodic (c.u P g) P
  right : (c.setup P g).RightE k P

open SmoothBranching.Cyl in
class MarkerAPI : Prop where
  regular {c : Spec} {P} (hc : c.Sound P) {k : ℕ} {g : Met}
      (hg : ∀ z ∈ eastWindow, ContDiffAt ℝ (k+1 : ℕ) g z) :
    c.Regular P k g

  close {c : Spec} {P} (hc : c.Sound P) {k : ℕ} (hk : 1 ≤ k)
      {g : Met} {g' : Hy Met}
      (hg : TendsCOn (k+100 : ℕ) uf @g' g eastWindow) :
    Close P k (c.setup P g) (c.u P g) (c.setup P g') (c.u P g')

  persists {d : ℕ} {c : Config d} {θ P} {g : Met}
      (h : c.Live θ P g) {ι : Type} {l : Filter ι} {gi : ι → Met}
      (hg : TendsCOn 600100 l gi g eastWindow) :
    (∀ᶠ i in l, c.Live θ P (gi i)) ∧
      Tendsto (fun i => c.mat P (gi i)) l (𝓝 (c.mat P g)) ∧
      Tendsto (fun i => c.square P (gi i)) l (𝓝 (c.square P g))

  plot {d : ℕ} {c : Config d} {θ P}
      {ι X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {l : Filter ι} {g : X → Met} {gi : ι → X → Met} {x : X}
      (h : c.Live θ P (g x))
      (hg : ∀ z ∈ eastWindow, TendsCAt 600100 l
        (fun i y => gi i y.1 y.2) (fun y => g y.1 y.2) (x,z)) :
    TendsCAt 6 l (fun i y => c.mat P (gi i y)) (fun y => c.mat P (g y)) x

  -- On cylinders:
  dial {p : ℕ} {c : Spec} (h : c.Sound (shift p)) {n k : ℕ} (lo : 1 ≤ k) (hi : k+100 ≤ n)
      {g : Fabric} (hg : (Cyc.gauge p n).mem g) (m : ℕ) :
    (Cyc.gauge p n).SmoothNear (dialGauge (shift p) k) m
      (fun g => (c.cell (shift p) (geP g)).dial) g

  clear_around {p : ℕ} {c : Spec} (h : c.Sound (shift p)) {n : ℕ} (lo : 100 ≤ n)
      {g : Fabric} (hg : (Cyc.gauge p n).mem g) (hc : c.Clear (shift p) (geP g)) :
    ∀ᶠ g' in (Cyc.gauge p n).around g, c.Clear (shift p) (geP g')

  -- On decoded inputs:
  lip_square {d : ℕ} {c : Config d} {θ P}
      {X : Type} [PseudoMetricSpace X] {v : X → U} {x : X}
      (h : c.Live θ P (met (v x)))
      (hv : (Iso 600100 univ).mem (v x))
      {S : Set X} (hs : S ∈ 𝓝 x) {C : ℝ}
      (hl : ∀ y ∈ S, ∀ z ∈ S, Iso 600100 univ (v y - v z) (C * dist y z)) :
    ∃ K, ∃ D ∈ 𝓝 x, LipschitzOnWith K (fun y => c.square P (met (v y))) D

  disk_lip {c : Spec} {P}
      {X : Type} [PseudoMetricSpace X] {v : X → U} {x : X}
      (h : c.Sound P)
      (hv : (Iso 600100 univ).mem (v x))
      {S : Set X} (hs : S ∈ 𝓝 x) {C : ℝ}
      (hl : ∀ y ∈ S, ∀ z ∈ S, Iso 600100 univ (v y - v z) (C * dist y z)) :
    ∃ S ∈ 𝓝 x, ∃ C > 0, ∀ y ∈ S, ∀ z ∈ S,
      (c.setup P (met (v y))).Keys (c.setup P (met (v z))) ∧
      Setup.iso 600000 ((c.setup P (met (v y))).wires - (c.setup P (met (v z))).wires)
        (C * dist y z) ∧
      Iso 600000 univ (c.u P (met (v y)) - c.u P (met (v z))) (C * dist y z)

  -- Behind the radial barrier:
  /-- Independence of the matrix from how the metric is supplied in
  the radial inflow strip. -/
  radial {d : ℕ} {c : Config d} {θ P} {g g' : Met}
      (h : c.Live θ P g) (h' : c.Live θ P g')
      (hp : Function.Periodic g (tx P 0)) (hp' : Function.Periodic g' (tx P 0))
      (he : EqOn g g' {z | 0.136 ≤ radF (sp z)}) :
    c.mat P g = c.mat P g'

namespace Spec.Sound

export MarkerAPI (regular close dial clear_around disk_lip)
end Spec.Sound

namespace Config.Live

export MarkerAPI (persists plot lip_square radial)

variable [MarkerAPI]

theorem level {d : ℕ} {c : Config d} {θ P} {g : Met}
    (h : c.Live θ P g) {k : ℕ}
    (lo : 600000 ≤ k) (hi : 10*k ≤ 8*θ.S)
    (hg : ∀ z ∈ eastWindow, ContDiffAt ℝ (k+1 : ℕ) g z) :
    Frame θ c.γ P k (c.setup P g) (c.u P g) c.β c.R :=
  h.frame.level lo hi (h.sound.regular hg).right (h.sound.regular hg).profile

end Config.Live

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East
