module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.PoleDefs
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cable
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Eq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cusp.Indicial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabWorkshopShop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.SeamBasic
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Interior

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Interior stabilization (IV, Theorem A)

Statements in I coordinates.
-/

set_option autoImplicit false

noncomputable section

@[expose] public section
open SmoothBranching

section
open Stabilization.Branching

open Filter SmoothBranching.EAlg Stabilization.Branching.EAlg
open scoped Topology Matrix

/-! ## Rays

We use slice time as parameter. We also give affine velocity for
the physical metric.
-/

/-- Physical metric in I. -/
def physical (u : Ground (Ten ℝ)) (z : V 4) : Mat 4 4 :=
  Real.exp (-2 * z 0) • (Ha.met u z)

structure Ray where
  x : ℝ → V 3
  v : ℝ → V 4

namespace Ray

variable (a : Ray)

def event (t : ℝ) : V 4 := tx t (a.x t)

/-- Density for physical affine time with respect to slice time. -/
def density (t : ℝ) : ℝ := (a.v t 0)⁻¹

/-- Spatial momentum (sign convention: using minus the metric dual). -/
def p (u : Ground (Ten ℝ)) (t : ℝ) : V 3 :=
  sp (-(physical u (a.event t) *ᵥ a.v t))

/-- Future-directed light ray (point condition). -/
structure Good (u : Ground (Ten ℝ)) (t : ℝ) : Prop where
  positive : 0 < a.v t 0
  null : bil (physical u (a.event t)) (a.v t) (a.v t) = 0
  moving : HasDerivAt a.event (a.density t • a.v t) t
  parallel : HasDerivAt a.v
    (-Coord.christApply (physical u) (a.event t) (a.density t • a.v t) (a.v t)) t
  nonzero : a.p u t ≠ 0

/-- A tidal lower bound: at a phase in the echo cycle, a screen
curvature with affine tangent is bounded below by a positive constant
times the inverse square of the density. Thus (with the signature scaling)
curvature blows up even as seen in a parallel frame along the null ray. -/
def Tidal (P : ℝ) (u : Ground (Ten ℝ)) : Prop :=
  ∃ c > 0, ∃ s : ℝ, ∀ n : ℕ,
    let t := s + n * P
    let g := physical u
    ∃ X, bil (g (a.event t)) (a.v t) X = 0 ∧
      0 < bil (g (a.event t)) X X ∧
      c * bil (g (a.event t)) X X ≤
        a.density t ^ 2 * Coord.riemannApply g (a.event t) X (a.v t) X (a.v t)

/-- Collapse signature on a marked ray. -/
structure Signature (P κ : ℝ) (u : Ground (Ten ℝ)) : Prop where
  good (t : ℝ) : a.Good u t
  inner (t : ℝ) : rad (a.x t) < 0.130
  recurrent : Function.Periodic a.x P
  momentum (t : ℝ) : a.p u (t + P) = Real.exp (-κ * P) • a.p u t
  density_scale (t : ℝ) :
    a.density (t + P) = Real.exp (-(2 - κ) * P) * a.density t
  finite : MeasureTheory.IntegrableOn a.density (Set.Ici 0)
  tidal : a.Tidal P u

end Ray

end

/-! ## Evolution and decay -/

open Stabilization.Branching

open Set Filter SmoothBranching.Cusp Stabilization.Branching.Cusp SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Stab
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances Stabilization.Branching.Cusp.Fast

/-- Closed interior slice. -/
def chamber : Set (V 3) := {x | rad x ≤ 0.130}

variable {θ : Turf}

/-- Equality of states. We use representatives in the whole space; only the
restriction to the chamber counts. -/
structure Same (x y : State θ) : Prop where
  displacement : EqOn x.pair.1 y.pair.1 chamber
  velocity : EqOn x.pair.2 y.pair.2 chamber
  slots : x.slots = y.slots

/-- `X^j` with bound M, using extension to the torus with that bound.
Thus one can take the restriction norm as inf over M such that this holds.
Wave level j means spatial Sobolev orders j and j − 1. We use this only
where both are very high; the definition takes continuous representatives. -/
def Bound (j : ℝ) (x : State θ) (M : ℝ) : Prop :=
  ∃ y, Same x y ∧ Ground.Phase.gauge j y.pair M ∧ ‖y.slots‖ ≤ M

/-- Cutoff function. -/
def collar (x : V 3) : ℝ :=
  Real.smoothTransition (1000 * (0.126 ^ 2 - rad x ^ 2))

/-- Position relative to a reference alignment: if `x` is represented as
`a.X ξ`, the relative position for alignment b is `b.X ξ`. We use this
formula near the ray only, cutting off to identity in a boundary collar. -/
def rel {n : ℕ} (a b : Frame.Slot n) (x : V 3) : V 3 :=
  x + collar x • (b.X (a.inv x) - x)

/-- A periodic base (field and slots on which one linearizes),
reduction settings and profile. The tape is given as one page, in
primitive form: the profile of a single pulse before dilation and rotation
is the L'th longitudinal derivative of this page. -/
structure Program (θ : Turf) where
  P : ℝ
  west : Ha.Setup
  rates : Frame.Rates
  cut : ℝ
  tape : Page
  base : Body θ
  rule : Readout θ → Slots θ

namespace Program

variable (p : Program θ)

def input (b : Body θ) : Input θ :=
  (p.rates, p.west.localS, b.u, b.slots)

def frame : ℝ → Frame.Slot θ.a :=
  (p.input p.base).frame

/-- Slot ODE RHS on any field and slot trajectory. It is computed from
finite jets at the marked ray (more precisely, at the ray position
specified by the slots). -/
def rhs (b : Body θ) (t : ℝ) : Slots θ :=
  p.rule ((p.input b).lens (depth θ) t)

/-- Taped field, in fixed coordinates. Sum of page responses at
times j P. -/
def play (b : Body θ) (t : ℝ) (y : V 3) : Ten ℝ :=
  ∑' j : ℤ, flash θ p.cut (j * p.P) p.tape (tx t y, (p.input b).view t)

/-- Remainder **in moving coordinates**. Near the ray the labels x
are related to the aligned variables by the fixed periodic relation

    x = (p.frame t).X (v, θ₁, θ₂),

independent of b. Thus the relative chart is the identity on the base. -/
def remainder (b : Body θ) : Ground (Ten ℝ) := fun t x =>
  let y := rel (p.frame t) (b.slots t).frame x
  b.u t y - p.play b t y

/-- Slot perturbation RHS. -/
def drhs (v : Body θ) (t : ℝ) : Slots θ :=
  deriv (fun h : ℝ => p.rhs (p.base + h • v) t) 0

/-- Remainder perturbation. The base rate, tape, etc. stay fixed.
Both field and chart are varied. -/
def drem (v : Body θ) : Ground (Ten ℝ) := fun t x =>
  deriv (fun h : ℝ => p.remainder (p.base + h • v) t x) 0

/-- State variation = remainder perturbation, its *time derivative*
(in moving coordinates), and the slot variation. -/
def dstate (v : Body θ) (t : ℝ) : State θ :=
  State.mk ((p.drem v).pair t) (v.slots t)

/-- Classical regularity for perturbations considered here, on a slab.
As with states, extensions are used; we take two-sided derivatives at both
ends of the slab. -/
structure Regular (v : Body θ) (T : Set ℝ) : Prop where
  cd : v.u.Class (θ.S / 100000 / 100) T
  slots (t : ℝ) (ht : t ∈ T) : ContDiffAt ℝ 2 v.slots t

/-- The field equation (in fixed coordinates) and slot ODE, both linearized,
on the slab. No state membership required here. -/
structure Linearized (v : Body θ) (T : Set ℝ) : Prop extends Regular v T where
  eqn (t : ℝ) (ht : t ∈ T) :
    EqOn (p.west.shrink.dF p.base.u v.u t) 0 chamber
  law (t : ℝ) (ht : t ∈ T) :
    HasDerivAt v.slots (p.drhs v t) t

open SmoothBranching.Weyl Stabilization.Branching.Cusp.Indicial

/-- Transport equations expressed without reference to a particular
implementation of `rule`. The `row` identity is in the localized Weyl
algebra on the three aligned spatial variables. -/
structure Transported (i : Input θ) (T : Set ℝ) : Prop where
  frame : i.Framed T
  lift : i.LiftLaw T
  row (t : ℝ) (ht : t ∈ T) (k : ℕ) (hk : k < N θ) :
    diff i.r (i.row (k + 1)) t =
      WOp.C (i.R t) * i.row (k + 1) t - Indicial.apply i.r (i.M t) (i.row k) t

/-- Checks for the slot rule. The transport checks are local, do not
require periodicity, and are logically prior to imposition of *any*
wave equation on the input. The smooth vector field must realize these
transport equations for an arbitrary evolution of the metric.
-/
structure Transport : Prop where
  smooth_rule (a : Readout θ) (ha : a.Fine) : ContDiffAt ℝ ∞ p.rule a
  run {b : Body θ} {l r : ℝ} (hl : l < r) (hb : Regular b (Icc l r))
      (fine : ∀ t ∈ Icc l r, ((p.input b).view t).Fine)
      (law : ∀ t ∈ Icc l r, HasDerivAt b.slots (p.rhs b t) t) :
    Transported (p.input b) (Icc l r)

/-- Checks for differentiating. In particular, `dstate` uses the
time derivative of the varied remainder; the joint C² condition makes
this equally the variation of the time derivative. -/
structure Differentiates (v : Body θ) (T : Set ℝ) : Prop where
  wave {t : ℝ} (ht : t ∈ T) {x : V 3} (hx : x ∈ chamber) :
    HasDerivAt (fun h : ℝ => p.west.shrink.F (p.base.u + h • v.u) t x)
      (p.west.shrink.dF p.base.u v.u t x) 0
  field {t : ℝ} (ht : t ∈ T) :
    HasDerivAt (fun h : ℝ => p.rhs (p.base + h • v) t) (p.drhs v t) 0
  remainder_cd {t : ℝ} (ht : t ∈ T) {x : V 3} (hx : x ∈ chamber) :
    ContDiffAt ℝ 2
      (fun z : ℝ × ℝ => p.remainder (p.base + z.1 • v) z.2 x) (0, t)

/-- Checks for the explicit reconstruction: the per-page wave has
leading term the specified lift of the transported profile, with the
normalized error (see `View.leadError`) decaying in the early regime
even with differentiation. It is localized to the corresponding dilated
support. The checks apply also when varying the field and slots, as the
Well conditions hold on an open set. -/
structure Reconstruction : Prop where
  open_view : IsOpen {w : View θ | w.Well p.cut}
  sum {w : View θ} (hw : w.Well p.cut) (z : V 4) (hz : ‖sp z‖ ≤ 0.6) :
    Summable (fun j : ℤ => flash θ p.cut (j * p.P) p.tape (z, w))
  lift {w : View θ} (hw : w.Well p.cut) : w.LiftFacts
  cd {w : View θ} (hw : w.Well p.cut) (d : ℝ) (y : V 3) :
    ContDiffAt ℝ ∞ (View.leadError p.cut p.tape) (d, y, w)
  support {w : View θ} (hw : w.Well p.cut) (o : ℝ) (z : V 4)
      (hz : w.r.dil (o - z 0) * w.frame.inv (sp z) ∉ tsupport p.tape) :
    flash θ p.cut o p.tape (z, w) = 0
  lead {H : Set (View θ)} (hH : IsCompact H) (hw : ∀ w ∈ H, w.Well p.cut)
      (k : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C, ∀ w ∈ H, ∀ d : ℝ, 0 ≤ d → ∀ y : V 3, ‖y‖ ≤ A →
      ‖iteratedFDeriv ℝ k (View.leadError p.cut p.tape) (d, y, w)‖ ≤
        C * Real.exp (-0.45 * θ.α * d * w.r.κ)

/-- Alignment and relative-coordinate checks.

Only the base and first-order perturbation are used. The relative map is
smooth with compactly supported departure from identity, and at the base is
exactly the identity. -/
structure Coordinates : Prop where
  aligned : Frame.Aligned p.P (Ha.met p.base.u) p.rates p.frame
  red : Frame.Red θ.a p.P (Ha.met p.base.u) (Frame.seam p.frame) p.rates
  view (t : ℝ) : ((p.input p.base).view t).Well p.cut
  footprint (t : ℝ) (y : V 3) (hy : ‖y‖ ≤ p.cut) :
    rad ((p.frame t).X y) < 0.12 ∧ tx t ((p.frame t).X y) ∉ p.west.locus
  smooth (t : ℝ) (b : Frame.Slot θ.a) (x : V 3) :
    ContDiffAt ℝ ∞ (fun z => rel z.1 z.2.1 z.2.2) (p.frame t, b, x)
  reference (t : ℝ) : rel (p.frame t) (p.frame t) = id
  near (t : ℝ) (b : Frame.Slot θ.a) (y : V 3) (hy : ‖y‖ ≤ p.cut) :
    rel (p.frame t) b ((p.frame t).X y) = b.X y
  far (t : ℝ) (b : Frame.Slot θ.a) (x : V 3) (hx : 0.126 ≤ rad x) :
    rel (p.frame t) b x = x

/-- The periodic base, slot/playback data used for the estimate. -/
structure Data : Prop extends p.Transport, p.Coordinates, p.Reconstruction where
  large : 10 ^ 10 ≤ θ.a ∧ θ.a ^ 100 ≤ θ.B ∧ θ.B ^ 100 ≤ θ.L ∧ θ.L ^ 100 ≤ θ.S
  range : p.rates.κ ∈ Ioo 0 1
  built : Page.Built θ p.tape
  no_accel : p.west.na = 0
  periodic : Function.Periodic p.base.u p.P
  slots_periodic : Function.Periodic p.base.slots p.P
  regular : Regular p.base univ
  eqn (t : ℝ) : EqOn (p.west.shrink.F p.base.u t) 0 chamber
  law (t : ℝ) : HasDerivAt p.base.slots (p.rhs p.base t) t
  differentiates {T : ℝ} (h : 0 < T) {v : Body θ} (hv : Regular v (Icc 0 T)) :
    p.Differentiates v (Icc 0 T)
  bounded : ∃ M, ∀ t,
    Bound (p.rates.s + 20 * θ.B) (State.mk ((p.remainder p.base).pair t) (p.base.slots t)) M

/-- On every finite slab:

* The IVP takes arbitrary initial data at level s+3. It is unique
  (modulo extensions), preserving the data level.
* For *any* unforced solution on the slab, the seam decay estimate holds.

States and solutions are written over ℝ; as usual for the complexified
equations (a pair of such equations), this estimate applies componentwise,
i.e. use max of the two bounds. -/
structure Evolution (γ C : ℝ) : Prop where
  ivp {T : ℝ} (h : 0 < T) {x : State θ} {M : ℝ} (hx : Bound (p.rates.s + 3) x M) :
    ∃ v, p.Linearized v (Icc 0 T) ∧ Same (p.dstate v 0) x
  unique {T : ℝ} (h : 0 < T) {v w : Body θ} (hv : p.Linearized v (Icc 0 T))
      (hw : p.Linearized w (Icc 0 T)) (hi : Same (p.dstate v 0) (p.dstate w 0))
      {t : ℝ} (ht : t ∈ Icc 0 T) :
    Same (p.dstate v t) (p.dstate w t) ∧ EqOn (v.u t) (w.u t) chamber
  bounded {T : ℝ} (h : 0 < T) {j : ℝ} (hj : j ∈ Icc (p.rates.s + 3) (p.rates.s + 4)) :
    ∃ K, ∀ v, p.Linearized v (Icc 0 T) → ∀ M, Bound j (p.dstate v 0) M →
      ∀ t ∈ Icc 0 T, Bound j (p.dstate v t) (K * M)
  decay {T : ℝ} (h : 0 < T) {v : Body θ} (hv : p.Linearized v (Icc 0 T))
      {M : ℝ} (hi : Bound (p.rates.s + 3) (p.dstate v 0) M)
      (n : ℕ) (hn : n * p.P ≤ T) :
    Bound (p.rates.s + 2) (p.dstate v (n * p.P)) (C * Real.exp (-γ * (n * p.P)) * M)

/-- Frame parameters also stay uniformly controlled in this estimate.
Thus, for example, one can smoothly relabel positions back to a
fixed aligned box with uniform cost. -/
def Frames (C : ℝ) : Prop :=
  ∀ t, ‖p.frame t‖ ≤ C ∧ ‖deriv p.frame t‖ ≤ C ∧
    Metric.closedBall (p.frame t) C⁻¹ ⊆ {b | b.OK}

/-- Physical signature on the marked ray. -/
def Marked : Prop :=
  ∃ a : Ray, (∀ t, a.x t = (p.frame t).X 0) ∧
    Bichar.normed (a.x 0, a.p p.base.u 0) = Frame.seam p.frame ∧
    a.Signature p.P p.rates.κ p.base.u

/-- Also place the ray at the source of the horizon `h`.
The conditions on `h` (in particular that its radii are in the interior)
are elsewhere in the headline statement. A metric extension is used;
on the chamber it must be the same metric. -/
def Source (h : RadGraph) : Prop :=
  ∃ g, EqOn g (Ha.met p.base.u) (sp ⁻¹' chamber) ∧
  ∃ (H : Geometry.Sheet) (src sink : ℝ → V 3) (k : ℝ),
    H.radGraph = h ∧ H.Pole g p.P θ.a src sink p.rates.κ p.rates.b k ∧
    Function.Periodic src p.P ∧ Function.Periodic sink p.P ∧
    Frame.seam p.frame = H.phase 0 (src 0)

end Program

/-- Theorem A(1) conclusion for one geometry, including its collapse
signature. This accompanies the conditions on the geometry and reduction
in the rest of the statement. -/
def Decays (θ : Turf) (rates : Frame.Rates) (P γ C : ℝ) (west : Ha.Setup)
    (u : Ground (Ten ℝ)) (h : RadGraph) : Prop :=
  0 < γ ∧ 0 < C ∧ ∃ p : Program θ,
    p.rates = rates ∧ p.P = P ∧ p.west = west ∧ p.base.u = u ∧
    p.Source h ∧ p.Data ∧ p.Marked ∧ p.Frames C ∧ p.Evolution γ C

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Interior
