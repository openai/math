module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Frame
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Path
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.ChartDefs
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.tralBoundsOnCylinder
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.JetsInLabelAndGraphCoordinates
public import OAI.Analysis.IncompressibleFlow.Vorticity.PeriodicEvolution


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set
open scoped ContDiff FastVector

namespace VorticityPreparation.VortexLayer.Graph
open Spec

/-! ### Physical solution in a patch -/

/-- Scaled velocity and frame derivative. -/
abbrev Vel := R3 × Mat 3 3

/-- A pair of state fields (for tracking magnified differences). -/
abbrev History := ℝ → Bool → R3 → GS

/-- Witness for a single state. -/
structure Body where
  ν : ℝ → ℝ
  H : ℝ → R3 → R3
  v : ℝ → R3 → R3
  m : ℝ → R3 → R3
  w : ℝ → R3 → R3
  δ : ℝ → R3 → ℝ
  fm : ℝ → R3 → R3
  fw : ℝ → R3 → R3
  fδ : ℝ → R3 → ℝ

namespace Body

/-- From flat labels to the graph variables. -/
def shift (b : Body) (p : Window) (t : ℝ) (x : R3) : R3 :=
  x + b.δ t (p.F t x) • ez

def pulled (b : Body) (p : Window) (t : ℝ) : R3 → GS :=
  p.readState t (b.m t) (b.w t) (b.δ t)

/-- `m` is impulse, `w` vorticity. The graph adds displacement `δ` in
longitude; the state tracks also its physical gradient. The reference chart
`p.F` moves at `H`; the physical velocity is `v`. -/
structure Equations (b : Body) (p : Window) (I : Set ℝ) (g : ℝ → R3 → GS) : Prop where
  motion : ∀ t ∈ I, ∀ x ∈ p.dom, HasDerivWithinAt (fun s => p.F s x)
    (b.H t (p.F t x)) (I ∩ Ici t) t
  linearized : ∀ t ∈ I, ∀ x ∈ p.dom,
    HasDerivWithinAt (fun s => fderiv ℝ (p.F s) x)
      ((fderiv ℝ (b.H t) (p.F t x)).comp (fderiv ℝ (p.F t) x)) (I ∩ Ici t) t
  reg_H : ∀ t ∈ I, Differentiable ℝ (b.H t)
  reg_v : ∀ t ∈ I, Differentiable ℝ (b.v t)
  div : ∀ t ∈ I, coordDivergence (b.v t) = 0
  reg_m : SpatialContDiffOn 2 b.m (I ×ˢ univ)
  reg_w : SpatialContDiffOn 2 b.w (I ×ˢ univ)
  curl_eq : ∀ t ∈ I, curl (b.m t) = b.w t
  imp : Impulses b.ν b.v b.fm b.m I
  vort : VorticityEquation b.ν b.v b.fw b.w I
  fastδ : p.fast = true → ∀ t ∈ I, b.δ t = 0
  reg_δ : SpatialContDiffOn 3 b.δ (I ×ˢ univ)
  reg_fδ : ∀ t ∈ I, Differentiable ℝ (b.fδ t)
  lon : ∀ t ∈ I, ∀ x ∈ box p.w p.B 6, b.fδ t (p.F t x) =
    if p.fast then 0 else p.lonSrc t (b.ν t) (b.v t - b.H t) x
  passive : Passive b.ν b.v b.fδ b.δ I
  gradient : Impulses b.ν b.v (fun t => grad (b.fδ t)) (fun t => grad (b.δ t)) I
  regular : SpatialContDiffOn 2 g (I ×ˢ box p.w p.B 5)
  encode : ∀ t ∈ I, ∀ x ∈ box p.w p.B 6, g t (b.shift p t x) = b.pulled p t x
  decode : ∀ t ∈ I, ∀ x ∈ box p.w p.B 5, b.shift p t (p.flat t x (g t x)) = x

/-- The scaled far velocity (`β` of the velocity excluding the small-radius kernel)
is given up to exponentially small error; the actual impulse/curl equations may have
tiny sources. -/
structure Local (b : Body) (p : Window) (I : Set ℝ) (ρ E M : ℝ)
    (root : ℝ → ℝ) (far : ℝ → R3 → Vel) (g : ℝ → R3 → GS) : Prop
    extends Equations b p I g where
  viscosity : ∀ t ∈ I, b.ν t = (root t / p.V) ^ 2
  velocity : ∀ t ∈ I, ∀ x ∈ box p.w p.B 6,
    ‖p.beta t x (b.v t - b.H t) - p.beta t x (biotSavart (ρ / p.R t) (b.w t)) -
      far t x‖ ≤ Real.exp (-4 * E)
  source : ∀ t ∈ I, ∀ x ∈ box p.w p.B 6,
    ‖b.fm t (p.F t x)‖ + ‖b.fw t (p.F t x)‖ ≤ p.m t * Real.exp (-4 * E)
  vort_bound : ∀ t ∈ I, ∀ y, ‖b.w t y‖ ≤ Real.exp E ∧ ‖fderiv ℝ (b.w t) y‖ ≤ Real.exp E
  sup : ∀ t ∈ I, ∀ x ∈ box p.w p.B 5, ‖g t x‖ ≤ M
  crude : ∀ t ∈ I, JetBoundOn 2 1 1 (g t) (box p.w p.B 5) (Real.exp E)

end Body

/-! ### Background scales and data -/

/-- Square root of viscosity multiplier, and far velocity. -/
structure Input where
  root : ℝ → Bool → ℝ
  far : ℝ → Bool → R3 → Vel

/-- Parameters for either the spectrum theorem or comparison. Besides
`Window` (chart, scaling frame and comparison region) and the time interval:
* `G` geometry/interval bound;
* `M` reference size (for scale separations);
* `E` exponential error exponent;
* `Z` controls `G`, `E` and `1/ρ`; powers of `Z` easily affordable in `M`;
* `ρ` physical velocity kernel cut radius (in units `1/R`);
* `s` secant magnification scale (signed).
-/
structure Setup extends Window where
  t₀ : ℝ
  t₁ : ℝ
  G : ℝ
  M : ℝ
  E : ℝ
  Z : ℝ
  ρ : ℝ
  s : ℝ

namespace Setup

variable (p : Setup)

def I := Icc p.t₀ p.t₁

def win (r : ℝ) := box p.w p.B r

/-- The cases come from the physical equation. -/
def Actual (u : Input) (g : History) : Prop :=
  ∀ i, ∃ b : Body, b.Local p.toWindow p.I p.ρ p.E p.M (fun t => u.root t i)
    (fun t => u.far t i) (fun t => g t i)

/-- Separation of geometry and kernel scales below `M`. -/
structure OK (C : ℕ) : Prop extends WinBounds p.toWindow p.I p.G p.M where
  time : p.t₀ ≤ p.t₁
  ρ_ok : Near.Small p.G p.E p.ρ
  logV : Real.log p.V ≤ Real.sqrt p.E
  Z_G : p.G ≤ p.Z
  Z_E : p.E ≤ p.Z
  Z_ρ : p.ρ⁻¹ ≤ p.Z
  large : (C : ℝ) ≤ p.E
  sep : p.Z ^ C ≤ p.M
  secant : |p.s| ≤ Real.exp (p.E / 10)

/-- Gevrey at local length `R⁻³`, radius `Z⁻¹`. -/
def FarJet (σ t : ℝ) (f : R3 → Vel) : Prop :=
  ∀ x ∈ p.win 8, ∀ k,
    JetBoundAt k σ p.Z⁻¹ (fun y => f (x + vertScale ((p.R t ^ 3)⁻¹) y))
      0 ((p.c t ^ 3 * p.M ^ 100)⁻¹)

/-- Bounds on the input, including scaled differences (and right continuity). -/
structure Good (σ : ℝ) (vis : Bool) (u : Input) : Prop where
  root_cont (i : Bool) : ContinuousOnR (fun t => u.root t i) p.I
  far_cont (i : Bool) : ∀ t ∈ p.I, ∀ x ∈ p.win 8, ContinuousWithinAt
    (fun y => u.far y.1 i y.2) ((p.I ∩ Ici t) ×ˢ p.win 8) (t, x)
  inviscid : vis = false → ∀ t ∈ p.I, u.root t = 0
  viscous : vis = true → ∀ t ∈ p.I,
    Both p.s (fun i => u.root t i - 1) ((p.M ^ 100)⁻¹) ((p.M ^ 100)⁻¹)
  far : ∀ t ∈ p.I, ∀ i, p.FarJet σ t (u.far t i)
  delta : ∀ t ∈ p.I, p.FarJet σ t (p.s • (u.far t true - u.far t false))

/-! ### Spectrum -/

/-- The initial hypothesis or the output at fixed time. -/
def Spectral (w : Weight) (q : ℕ) (d : ℝ) (g : Bool → R3 → GS) (A : ℝ) : Prop :=
  ((Vert w d q).pair p.s).Bounds (Function.uncurry g) A

/-! ### Comparison -/

/-- A derivative hypothesis on actual fields, for comparison after the spectrum theorem
(or on an explicit comparator in place of a second solution). -/
abbrev PairJet (d : ℝ) (f : Bool → R3 → GS) : Prop :=
  DJets 4 d p.s f (p.win 3) p.M

def Close (r : ℝ) (g h : Bool → R3 → GS) (A A' : ℝ) : Prop :=
  ∀ x ∈ p.win r, Both p.s (fun i => g i x - h i x) A A'

/-- A comparison input concerning the two far velocities. They are compared
at **common physical points**, which may move between the two settings of the
perturbation toggle (we use exactly the points given by the comparator graph). -/
def FarDiff (Δ : ℝ) (u v : Input) (h : History) : Prop :=
  ∀ t ∈ p.I, ∀ x ∈ p.win 3,
    Both p.s (fun i =>
      let y := p.flat t x (h t i x)
      u.far t i y - v.far t i y) (Δ ^ 2 / (p.c t * p.M ^ 20)) (Δ / (p.c t * p.M ^ 20))

end Setup

/-! ### Theorems -/

class Law : Prop where
  /-- On one patch, the state stays close to a spectral model. -/
  spectrum (σ : ℝ) (q : ℕ) (hq : 3 ≤ q) : ∃ C : ℕ,
    ∀ {p : Setup} {vis : Bool} {w : Weight} {u : Input} {g : History},
    p.OK C → (∀ t ∈ p.I, EulerScales p.toFrame vis t p.M) →
    w.cap = p.E → Allows w (p.Z ^ C) → w.size ^ C ≤ p.M →
    p.Good σ vis u → p.Actual u g →
    ∀ {f}, p.Spectral w q (p.vert vis p.t₀) f p.M →
    (∀ i, ∀ x ∈ p.win 3, ‖g p.t₀ i x - f i x‖ ≤ Real.exp (-p.E / 2)) →
    ∀ t ∈ p.I, ∃ h, p.Spectral w q (p.vert vis t) h (p.M ^ 2) ∧
      (∀ i, Low w (h i) ∧ ContDiff ℝ ∞ (h i)) ∧
      ∀ i, ∀ x ∈ p.win 2, ‖g t i x - h i x‖ ≤ Real.exp (-p.E / 4)
  /-- If the initial state is almost undamped and not too vertically expensive
  then on a deep interval it moves very little. -/
  frozen (σ : ℝ) : ∃ C : ℕ,
    ∀ {p : Setup} {u : Input} {g : History},
    p.OK C → p.Good σ true u → p.Actual u g →
    (∀ t ∈ p.I, p.PairJet (p.d t) (g t)) →
    ∀ {f : Bool → R3 → GS} {d}, p.PairJet d f →
    (∀ t ∈ p.I, p.M ^ 20 * p.d t ≤ d) →
    (∀ t ∈ p.I, ∀ i, ∀ x ∈ p.win 3, ∀ j, p.damping t j * f i x j = 0) →
    p.Close 3 (g p.t₀) f ((p.M ^ 10)⁻¹) ((p.M ^ 10)⁻¹) →
    ∀ t ∈ p.I, p.Close 2 (g t) f p.M⁻¹ p.M⁻¹
  /-- Compare to an Euler launch with some stronger vertical regularity.
  In an application one can choose Δ in terms of the global state discrepancy to
  obtain the required far velocity bound, then absorb the global discrepancy. -/
  compare (σ : ℝ) : ∃ C : ℕ,
    ∀ {p : Setup} {u v : Input} {g h : History} {d Δ : ℝ},
    p.OK C → p.fast = false →
    p.Good σ true u → p.Actual u g →
    p.Good σ false v → p.Actual v h →
    (∀ t ∈ p.I, p.PairJet (p.d t) (g t)) →
    (∀ t ∈ p.I, p.PairJet d (h t)) →
    Δ ∈ Icc (Real.exp (-p.E / 10)) (p.M ^ 2) →
    (∀ t ∈ p.I, p.d t ≤ Δ ^ 2 / p.M ^ 20 * d) →
    (∀ t ∈ p.I, p.c t * p.R t / p.V ≤ Δ ^ 2 / p.M ^ 20) →
    p.FarDiff Δ u v h →
    p.Close 3 (g p.t₀) (h p.t₀) (Δ ^ 2 / p.M ^ 10) (Δ / p.M ^ 10) →
    ∀ t ∈ p.I, p.Close 2 (g t) (h t) (Δ ^ 2 / p.M) (Δ / p.M)

end VorticityPreparation.VortexLayer.Graph

end

end OAI.MathematicalPhysics.NavierStokes
