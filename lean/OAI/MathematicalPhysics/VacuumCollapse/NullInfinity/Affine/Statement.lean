module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorGeoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManEnds

/-!
# Paper II.A: the time remaining at null infinity

This file culminates in `TimeRemaining`; see the `Affine` top-level file for
the theorem.
We use the SB manifold/metric vocabulary.

The hypotheses below work patch by patch, and only along the **one**
generator in question (no global collar assumptions). In particular we need no
common extension manifold containing the spacetime and collar. We take from
the optical collar:

* small physical charts with coordinates (u, y, ...);
* the trajectory of our generator on y = 0 in those same coordinates;
* agreement near common generator points;
* the half-space property at ordinary points, and a barrier if terminal.

Beyond the cut we only use a germ of the generator and an estimate comparing
its tangent to the normal field N on the physical side: we don't even need
the metric itself there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Affine

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Set Filter
open scoped Topology

/-- Physical spacetime (`U` open in `M`; `g` time-oriented Lorentz metric
on it), with normalization c. -/
structure Scene extends Region where
  c : ℝ
  positive : 0 < c
  regular : g.Regular 2 U

variable {S : Scene}

/-!
## Optical patches

cf. Paper II "Light and affine length at null infinity", local hypotheses.
Take small subcharts (say boxes). Coordinates u, y are the first two;
we use these two symbols also on vectors for the corresponding components
(e.g. y v = dy(v)). Norms are sup norms. By localizing and increasing
the constant C we can put the bounds in the form here; temporality
in particular gives a uniform bound on a small patch by compactness.
-/

abbrev u (x : V 4) : ℝ := x 0
abbrev y (x : V 4) : ℝ := x 1

def Scene.Ω (S : Scene) (x : V 4) : ℝ := y x / S.c

structure PatchData (S : Scene) where
  /-- Chart on the physical part. -/
  e : OpenPartialHomeomorph S.M (V 4)
  /-- Conformal metric in these coordinates. -/
  h : V 4 → Mat 4 4
  /-- grad y -/
  N : V 4 → V 4
  /-- Leading Hessian coefficient -/
  ψ : V 4 → ℝ
  /-- Local bound -/
  C : ℝ
  /-- Boundary generator in this patch, parametrized by
  τ = Bondi time relative to arrival -/
  q : ℝ → V 4
  /-- The τ-domain of q -/
  dom : Set ℝ

namespace PatchData

variable (d : PatchData S)

abbrev phys := S.g.inChart d.e
abbrev Γ := Coord.christApply d.h

/-- Conformal covariant derivative of N. -/
def Hess (x v : V 4) : V 4 :=
  fderiv ℝ d.N x v + d.Γ x v (d.N x)

/-- Directional bounds (homogeneously for causal vectors of any size);
includes quantitative temporality of u - y. -/
structure Directional (x v : V 4) : Prop where
  sign : y v ≤ 0
  temporal : ‖v‖ ≤ d.C * (u v - y v)
  conn : ‖d.Γ x v v‖ ≤ d.C * (‖v‖ - y v / √(y x)) * ‖v‖
  hess : |y (d.Γ x v v)| ≤ d.C * (‖v‖ - y v / √(y x)) * (-y v)

/-- Interior identities and estimates. -/
structure Optical (x : V 4) : Prop where
  pos : 0 < y x
  conformal : d.h x = S.Ω x ^ 2 • d.phys.mat x
  metric : Coord.IsMetricAt 1 d.h x
  diff : DifferentiableAt ℝ d.N x
  dual (v) : bil (d.h x) v (d.N x) = y v
  null : y (d.N x) = 0
  bounded (v w) : |bil (d.h x) v w| ≤ d.C * ‖v‖ * ‖w‖
  bounded_N : ‖d.N x‖ ≤ d.C
  directional {v} : d.phys.causal x v → d.Directional x v
  christ (v w) : ‖d.Γ x v w‖ ≤ d.C / √(y x) * ‖v‖ * ‖w‖
  christ_N (v) : ‖d.Γ x (d.N x) v‖ ≤ d.C * ‖v‖
  leading : |d.ψ x| ≤ d.C / √(y x)
  /-- Hessian estimate (with one index raised) -/
  mixed (v) : ‖d.Hess x v - (d.ψ x * y v) • d.N x‖ ≤ d.C * √(y x) * ‖v‖

structure OnGenerator (τ : ℝ) : Prop where
  boundary : y (d.q τ) = 0
  velocity : HasDerivAt d.q (S.c⁻¹ • d.N (d.q τ)) τ
  /-- Tangential Lipschitz / transverse half-Hölder bound.
  For the paper's hypothesis: integrate the O(1/√y) derivative bound
  to the trace; the trace itself is locally Lipschitz. -/
  modulus {x} : x ∈ d.e.target →
    ‖d.N x - d.N (d.q τ)‖ ≤ d.C * (‖x - d.q τ‖ + √(y x))

end PatchData

structure Patch (S : Scene) extends PatchData S where
  chart : IsChart S.M 2 e
  source : e.source ⊆ S.U
  open_dom : IsOpen dom
  large : 1 ≤ C
  optical {x} : x ∈ e.target → toPatchData.Optical x
  trace {τ} : τ ∈ dom → toPatchData.OnGenerator τ

namespace Patch

variable (P Q : Patch S)

def transition : V 4 → V 4 := Q.e ∘ P.e.symm
abbrev dtransition := fderiv ℝ (P.transition Q)

/-- Compatibility used at a common generator point:
overlap on physical side, y shared, transition continuous up
to that point, with bounded differential taking N to N. -/
structure Compatible (τ : ℝ) : Prop where
  tendsto : Tendsto (P.transition Q) (𝓝[P.e.target] (P.q τ)) (𝓝 (Q.q τ))
  overlap : ∃ K : ℝ, ∀ᶠ x in 𝓝[P.e.target] (P.q τ),
    P.e.symm x ∈ Q.e.source ∧
    y (P.transition Q x) = y x ∧
    ‖P.dtransition Q x‖ ≤ K ∧
    P.dtransition Q x (P.N x) = Q.N (P.transition Q x)

/-- Half-space of physical points -/
def Ordinary (τ : ℝ) : Prop :=
  ∀ᶠ x in 𝓝 (P.q τ), 0 < y x → x ∈ P.e.target

/-- No exit at x with physical endpoint. We only test causal geodesics,
at times s through which they live. -/
def Barrier (x : V 4) : Prop :=
  ∀ {v s}, S.g.IsCausal v → S.g.Lives S.U v s →
    (∀ᶠ t in 𝓝[<] s, S.g.pos S.U v t ∈ P.e.source) →
    Tendsto (P.e ∘ S.g.pos S.U v) (𝓝[<] s) (𝓝 x) →
    x ∈ P.e.target

/-- The generator continues past the terminal point, to the missing side;
near the cut the missing physical boundary really is missing. -/
structure Terminal (τ : ℝ) : Prop where
  beyond : ∃ᶠ s in 𝓝[>] τ, P.q s ∉ closure P.e.target
  barrier : ∀ᶠ x in 𝓝 (P.q τ), 0 < y x → P.Barrier x

end Patch

/-- Geometry along the generator, including at the starting point. -/
structure Collar (S : Scene) where
  /-- Remaining Bondi time (through which the collar is prescribed),
  +∞ or finite (including 0) -/
  gap : EReal
  nonneg : 0 ≤ gap
  cover : Set (Patch S)
  ordinary {τ : ℝ} : 0 ≤ τ → (τ : EReal) < gap →
    ∃ P ∈ cover, τ ∈ P.dom ∧ P.Ordinary τ
  terminal {τ : ℝ} : (τ : EReal) = gap →
    ∃ P ∈ cover, τ ∈ P.dom ∧ P.Terminal τ
  compatible {τ : ℝ} : 0 ≤ τ → (τ : EReal) ≤ gap →
    ∀ {P Q}, P ∈ cover → Q ∈ cover → τ ∈ P.dom → τ ∈ Q.dom → P.Compatible Q τ

/-!
## Measurement

As in SB, use preferred charts for tangent vectors on M; the geodesics
here are in the physical region `S.U`. `Lives` tests existence up to a given
time; the flow on its life interval is the maximal geodesic. As usual terms
are total with values only relevant on their intended domain. In particular,
arrival is enough to make eventual use of arrival coordinates (and
transversality of arrival, which is itself part of our conclusion, gives
eventual nonvanishing of the denominator in the ratio).
-/

/-- Remaining physical affine length: supremum of the life interval,
in extended reals. Use at data based in the physical region (so positive). -/
def lifetime (S : Scene) (l : Tangent S.M) : EReal :=
  ⨆ t ∈ S.g.life S.U l, (t : EReal)

/-- Nonzero future null -/
structure Photon (S : Scene) (l : Tangent S.M) : Prop where
  causal : S.g.IsCausal l
  null : S.g.normSq l = 0
  ne : l.vec ≠ 0

/-- One photon arriving at the starting point of our generator. -/
structure Arrival (S : Scene) where
  collar : Collar S
  start : Patch S
  mem : start ∈ collar.cover
  dom : 0 ∈ start.dom
  /-- Photon data at time 0 -/
  l : Tangent S.M
  light : Photon S l
  /-- Arbitrary interval up to arrival -/
  I : Set ℝ
  zero : 0 ∈ I
  interval : I.OrdConnected
  lives : I ⊆ S.g.life S.U l
  chart : ∀ᶠ t in upperEnd I, S.g.pos S.U l t ∈ start.e.source
  tendsto : Tendsto (start.e ∘ S.g.pos S.U l) (upperEnd I) (𝓝 (start.q 0))

namespace Patch

/-- Position coordinates -/
abbrev x (P : Patch S) (l : Tangent S.M) := P.e l.base
/-- Velocity coordinates -/
abbrev vec (P : Patch S) := Tangent.coord S.M P.e

end Patch

namespace Arrival

variable (a : Arrival S)

/-- Photon state -/
abbrev ray := S.g.flow S.U a.l

/-- Photon position -/
abbrev η := S.g.pos S.U a.l

/-- Physical pairing with the first velocity -/
def pair (W : ℝ → V 4) (t : ℝ) :=
  bil (S.g.mat (a.η t)) (a.ray t).vec (W t)

/-- Second photon as launched at time t -/
def launch (W : ℝ → V 4) (t : ℝ) : Tangent S.M :=
  ⟨a.η t, W t⟩

/-- Parallel vector field in physical metric -/
def Parallel (W : ℝ → V 4) :=
  S.M.ParallelOn S.g.mat a.η W a.I

/-- In the arrival patch: position -/
abbrev x (t : ℝ) := a.start.x (a.ray t)

/-- In the arrival patch: velocity of arriving photon as normalized
for the conformal metric -/
def v (t : ℝ) := (S.Ω (a.x t) ^ 2)⁻¹ • a.start.vec (a.ray t)

/-- In the arrival patch: launch velocity -/
abbrev w (W : ℝ → V 4) (t : ℝ) := a.start.vec (a.launch W t)

/-- Velocity ratio from II "Remaining physical affine length" -/
def ratio (W : ℝ → V 4) (t : ℝ) :=
  a.pair W t / y (a.v t)

end Arrival

/-- Parallel field along the arriving ray, initialized at any point with
any non-collinear future null velocity. -/
structure Test (a : Arrival S) (W : ℝ → V 4) : Prop where
  parallel : a.Parallel W
  init : ∃ t ∈ a.I, Photon S (a.launch W t) ∧ ∀ r : ℝ, W t ≠ r • (a.ray t).vec

/-- **Theorem II.A**. The arrival itself occurs at infinite physical
affine time and is transverse. Vectors have parallel
transport. Transport any transverse future null velocity (equivalently,
future null with strictly negative pairing with the first photon). The
velocity ratio has a strictly positive limit bStar, the launch velocity
tends to bStar times N, and the remaining physical affine times tend to
the remaining Bondi time divided by c bStar. -/
def TimeRemaining : Prop :=
  ∀ (S : Scene) (a : Arrival S),
    Ici 0 ⊆ a.I ∧
    (∃ vEnd : V 4, y vEnd < 0 ∧ Tendsto a.v atTop (𝓝 vEnd)) ∧
    (∀ t ∈ a.I, ∀ w : V 4, ∃ W, a.Parallel W ∧ W t = w) ∧
    ∀ W, Test a W →
      (∀ t ∈ a.I, Photon S (a.launch W t)) ∧
      ∃ bStar > (0 : ℝ),
        Tendsto (a.ratio W) atTop (𝓝 bStar) ∧
        Tendsto (a.w W) atTop (𝓝 (bStar • a.start.N (a.start.q 0))) ∧
        Tendsto (fun t => lifetime S (a.launch W t)) atTop
          (𝓝 (a.collar.gap / ((S.c * bStar : ℝ) : EReal)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Affine
