module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Core
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key.Receipt
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.GlobalK.Key.Context
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Far
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.RaysSeed
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Shop

/-!
# A local expansion through the focus

Interface for the interior solver of Hl (cf. [V] K3–7).

We use the matching-game framework to express the interior expansion,
all the way through the focus, parametrically in admissible seeds.
It gives:

* arbitrarily many orders, including the quartic scattering response
  needed to close a pinned phase session;
* approximate solutions (the final condition after saturation) in a
  nonlinear family and in response to linear requests;
* focus and regular-site data of the nonlinear approximate solutions.
  This includes local tests for the linearization at a focus, using an
  interior-only retarded expansion with a local version of the controller.

The implementation of an interior cell is abstract here (`Staff`).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Polar

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Filter SmoothBranching.Ultra SmoothBranching.Stab.Laser.Ray SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.GlobalK SmoothBranching.Stab.Laser.GlobalK
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-- Focus and background (standard geometry). -/
structure Spot where
  k : Key
  i : Fin k.count

namespace Spot

variable (c : Spot)

abbrev Core : Prop := c.k.Core
abbrev Range := c.k.Range
abbrev freq : Scale := c.k.ω

abbrev a : Hy ℝ := c.freq.a
abbrev cost : Budget := c.freq.sub

abbrev chart : V 4 → V 4 := c.k.fleet.chart c.i
abbrev loc : V 4 → V 4 := c.k.fleet.toChart c.i

abbrev cove := c.k.cove c.i

abbrev mean := c.cove.media
abbrev wave := c.cove.wave
abbrev phase := c.cove.phase
abbrev phys := c.cove.phys
abbrev vary := c.cove.vary

/-! ### Edge projection -/

open Classical in
def select (x : V 4) : Half :=
  if x ∈ c.k.lane c.i .out 10 then .out else .back

/-- On an edge the phase increment over base phase is simply read
from one branch's phase change in the state. -/
def project : State →ₗ[ℝ] View where
  toFun u := (u.1 ∘ c.loc, (fun x => u.2.1 (c.select x) (c.loc x)), c.wave u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Spot

namespace Spot

open Branching.Stab.Port SmoothBranching.Stab.Port

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (c : Spot)

/-! ## Inputs -/

/-- Seed and controller data required at a focus.
Use the slim budget for the leading amplitude: we need to control
the first nontrivial through-forcing in this budget. -/
structure Supply (δ r : Hy ℝ) (D : Hy Control.Device) (A : Hy DomeAmp) : Prop where
  core : c.Core
  time : Control.Narrow c.cost δ
  angle : Control.Narrow c.cost r
  seed : SeedLocal c.k c.i c.freq.slim δ r D A
  pocket : c.k.Pocket c.i δ r D

/-- Nonlinear roles. Gain is a linear functional of the parameter.
No other data required. -/
structure Tune (α : P →L[ℝ] ℝ) (nl : Hy P → Role) : Prop where
  nonlinear (p : Hy P) : (nl p).kind = .nonlinear
  gain (p : Hy P) : Ev ((nl p).gain = α p)

/-- Linear role at the chosen parameter. No support requirement on the force;
it can in particular act on the focus. -/
structure Solo (α : P →L[ℝ] ℝ) (p : Hy P) (v : Role) : Prop where
  limited : Limited p
  kind : v.kind ≠ .nonlinear
  gain : Ev (v.gain = α p)
  smooth : Ev (ContDiff ℝ ∞ v.force)
  bound (x : Hy (V 4)) : Limited x → AllJetAt c.cost 1 v.force x

/-! ## Physical outputs -/

def equation (u : MeanFn) : MeanFn :=
  fun x => Reduced.form.resid (c.k.param x, j2 u x)

def lin (u : MeanFn) (x : V 4) : LC SymIx ℝ :=
  Reduced.form.lin (c.k.param x, j2 u x)

def dEquation (u du : MeanFn) : MeanFn :=
  fun x => (c.lin u x).resid (j2 du x)

abbrev region : Set (V 4) := c.k.fleet.diamond c.i (7 * c.k.fleet.L)
abbrev edge : Set (V 4) := c.k.overlap c.i c.k.low

def Supported (v : View) : Prop :=
  ∀ x ∈ c.edge, x ∉ c.k.aperture c.i c.k.low → ∀ t, v.2.2 (x,t) = 0

open Branching.Stab.Laser SmoothBranching.Stab.Laser

/-- Regular-site representative. -/
def rep (b : ℝ) (v : State) : Next.Rep :=
  (c.mean v, c.wave v, c.phase b v)

/-- Conclusions at a limited parameter in the nonlinear family. -/
structure Result (h : Hy ℝ) (p : Hy P) (s : Hy (P → State)) : Prop where
  joint (x : Hy (V 4)) : Ev (x ∈ c.region) →
    AllJetAt c.freq.poly 1 (fun y => c.phys c.a (s y.1) y.2) (p,x)
  resid (x : Hy (V 4)) : Ev (x ∈ c.region) →
    Far.FadesAt c.freq (fun y => c.equation (c.phys c.a (s y.1)) y.2) (p,x)
  near (x : Hy (V 4)) : Ev (x ∈ c.region) →
    ‖c.phys c.a (s p) x - c.k.base x‖ ≺ 1
  support : Ev (c.Supported (c.project (s p)))
  match_edge : Ev (Set.EqOn (c.phys c.a (s p)) (c.k.realize c.a (c.project (s p))) c.edge)
  regular (y : V 4) : y ∈ c.region → y ≠ (c.k.fleet.node c.i).event →
    Far.Regular c.k Reduced.qform c.k.param (c.phys c.a (s p)) (c.rep c.a (s p)) y
  packet : Focus.Packet c.freq (c.k.context c.i) c.k.param (c.phys c.a (s p))
  test : Ev (|h| ≤ 8) → Focus.Test c.freq (c.k.context c.i).node
    ((c.k.context c.i).lin c.k.param (c.phys c.a (s p)))

lemma phys_zero (b : ℝ) : c.phys b 0 = c.k.base := by
  ext x : 1
  change c.k.base x + 0 + b^4 • 0 = c.k.base x
  rw [add_zero, smul_zero, add_zero]

/-- Conclusions for a linear response in a given background. -/
structure Reply (v : Role) (s t : Hy State) : Prop where
  jet (x : Hy (V 4)) : Ev (x ∈ c.region) →
    AllJetAt c.freq.poly 1 (c.vary c.a s t) x
  resid (x : Hy (V 4)) : Ev (x ∈ c.region) →
    Far.FadesAt c.freq (c.dEquation (c.phys c.a s) (c.vary c.a s t) - c.a^4 • v.force) x
  support : Ev (c.Supported (c.project t))
  match_edge : Ev (Set.EqOn (c.vary c.a s t)
    (c.k.variation c.a (c.project s) (c.project t)) c.edge)

end Spot

/-! ## Building an interior cell -/

class Staff where
  prepare {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (c : Spot) (A : Hy DomeAmp) (α : P →L[ℝ] ℝ) : ICell P State

namespace Spot

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (c : Spot)

/-- The interior cell (with known edge view). -/
def cell [Staff] (A : Hy DomeAmp) (α : P →L[ℝ] ℝ) : ICell P State :=
  { Staff.prepare c A α with view := c.project }

/-- Interior cell guarantees. -/
structure Promise [FiniteDimensional ℝ P] (δ r : Hy ℝ) (D : Hy Port.Control.Device)
    (A : Hy DomeAmp) (α : P →L[ℝ] ℝ) (nl : Hy P → Role) (I : ICell P State) : Prop where
  builds : I.Builds c.k c.i (beamPair c.k c.i A) nl
  responds {p v} : c.Solo α p v →
    I.Responds c.k c.i (beamPair c.k c.i A) nl p v (c.k.receipt c.i δ r D v.gain)
  result {s} {p : Hy P} : (I.sheet nl).Captured c.k s → Limited p → c.Result (α p) p s
  reply {s p v t} : (I.sheet nl).Captured c.k s → c.Solo α p v →
    (I.thread v).AllRates (s p) t → c.Reply v (s p) t

end Spot

class Builder [Staff] : Prop where
  promise {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
      {c : Spot} {δ r D A} {α : P →L[ℝ] ℝ} {nl} :
    c.Supply δ r D A → Spot.Tune α nl →
    c.Promise δ r D A α nl (c.cell A α)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Polar.Shop
