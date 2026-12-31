module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget
public import OAI.Analysis.AsymptoticField.MovingDomain.LinearizedEuler
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Geometry
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Definition

/-!
# Core station hypotheses

Timing and background geometry on a Desk (Paper III).

Use Era = smallest workspace, as at launch. The workspace slices
increase along reaches, and are locally constant on clock days as
required of a ledger. The compact support marker increases (it need
not be the vorticity support itself). For the extra color tests in K,
the workspace is still Era over each sky period, and Y is awake. For
the other two tiers the geometry is simpler: no stars, simply product
workspace and marker.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SpatialIntegral
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.StressInverse

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-- Absolute allowance used in E for the real propagation estimate. -/
abbrev petty := Real.exp 3

namespace ProbeBudget
variable [Scale] [Params] (d : ProbeBudget)

/-- Largest workspace. -/
def omega := MovingDomain.fibre d.D d.act

/-- Workspace at launch. -/
def era := MovingDomain.fibre d.D d.launch

def eraLedger := d.L.restrict (d.U ×ˢ d.era)

/-- Late workspace times. -/
def days := d.U ∩ d.active

/-- End of taper (the taper has taken the interaction
term down to zero). -/
def done := d.act + 3 * tick

/-- Propagate from s to t, normally s ≤ t but we also
include propagation to the left from launch in the collar. -/
def Reaches (s t : 𝓡) := s ∈ uIcc d.launch t

structure Timing : Prop where
  dial : d.dial.OK
  /-- Width separation (in particular leaves room to split
  a beacon wave). -/
  gap : d.tier.smooth ^ 64 ≤ ‖d.dial.beacon‖
  /-- U within hours. -/
  hours : d.U ⊆ Ports.hours
  lateStart : ∀ t ∈ d.U, 0.2 ≤ t
  final : ∀ t ∈ d.U, ∀ s ∈ Ports.hours, t ≤ s → s ∈ d.U
  start : d.launch ∈ d.U
  pier : d.launch ≤ d.pier
  act : d.pier + tick ≤ d.act
  endAct : d.act ≤ 0.4

/-- Workspace, support and color axioms. -/
structure Layout : Prop where
  ok : d.L.OK
  paidOK : d.paid.OK
  z_lb : ∀ t ∈ d.U, d.tier.payZ ≤ d.z t
  z_ub : ∀ t ∈ d.U, d.z t ≤ d.tier.resolution
  epoch : Epoch d.eraLedger d.launch d.pier d.stars
  sky : ∀ s ∈ d.stars, ∀ t ∈ s.color.period, MovingDomain.fibre d.D t = d.era
  nonK : d.tier ≠ .K →
    d.stars = ∅ ∧ d.D = d.U ×ˢ d.era ∧ d.K = d.U ×ˢ MovingDomain.fibre d.K d.launch
  increase : ∀ t ∈ d.U, ∀ s, d.Reaches s t →
    MovingDomain.fibre d.D s ⊆ MovingDomain.fibre d.D t ∧
      MovingDomain.fibre d.K s ⊆ MovingDomain.fibre d.K t
  omega : ∀ t ∈ d.days, MovingDomain.fibre d.D t = d.omega ∧
    MovingDomain.fibre d.K t = MovingDomain.fibre d.K d.act
  sub : ∀ t ∈ d.U, MovingDomain.fibre d.D t ⊆ d.omega
  inlage : MovingDomain.Inlage d.U d.D d.K
  complement : IsOpen (d.D \ d.K)
  stable : ∀ p ∈ d.K, ∀ x, ‖x‖ ≤ d.tier.speed⁻¹ → (p.1, p.2 + x) ∈ d.K
  closed : IsClosed d.body
  body : d.body ⊆ MovingDomain.fibre d.K d.act

/-- Gradient of the reference velocity and its skew. -/
abbrev A := MovingDomain.strainY d.Y
abbrev B := Geo.skew d.Y

/-- Geometry common to all stages. -/
structure Ribbon : Prop where
  move : MovingDomain.Move d.D d.Y
  geometry : ∀ t ∈ d.U, Geo.Ribbon (d.L.day t) d.Y d.tier.G d.tier.resolution
  inside : MovingDomain.Inside d.D d.K d.B
  lips : ∀ t ∈ d.days, (d.L.day t).Lips d.Y (MovingDomain.dot d.Y) d.tier.G
  awake : ∀ s ∈ d.stars, Awake s d.Y
  skew : d.Starry d.B
  /-- P has tall late geometry; in particular A and the late frame
  are themselves tall. -/
  tallP : d.tier = .P →
    ∀ t ∈ d.days, Geo.Ribbon (d.paid.day t) d.Y d.tier.G d.tier.G

/-- For P/K: real propagation weight. -/
structure Weight (w : 𝓡 → ℝ) : Prop where
  lo : ∀ t ∈ d.U, d.tier.resolution⁻¹ ≤ w t
  hi : ∀ t ∈ d.U, w t ≤ d.tier.G
  same : ∀ t ∈ d.U, ∀ s, d.clock.same t s → w t = w s
  receipt : ∀ t ∈ d.U, d.pier ≤ t → d.tier.G⁻¹ ≤ w t
  contract : ∀ t ∈ d.U, ∀ s, d.Reaches s t → s ≤ d.done →
    ∀ x ∈ MovingDomain.fibre d.K s,
      ‖(MovingDomain.frame d.Y (t, x))⁻¹ᵀ *
        (MovingDomain.frame d.Y (s, x))ᵀ‖ * ‖d.B (s, x)‖ * w s ≤ w t / 4

/-- For E: depth weights. -/
structure Depth : Prop where
  lo : ∀ t ∈ d.U, 1 ≤ d.depth t
  hi : ∀ t ∈ d.U, d.depth t ≤ d.tier.resolution
  same : ∀ t ∈ d.U, ∀ s, d.clock.same t s → d.depth t = d.depth s
  receipt : ∀ t ∈ d.U, d.pier ≤ t → d.depth t ≤ d.tier.G
  late : ∀ t ∈ d.days, d.depth t = 1
  mono : AntitoneOn d.depth d.U
  earlier : ∀ t ∈ d.U, t ≤ d.launch → d.depth t = d.depth d.launch

/-- Pointwise depth-weighted smallness test. Used on the workspace
and separately on a larger circle workspace through the depth test. -/
def Fine (t : 𝓡) (x : AsymptoticVector3) : Prop :=
  ‖Geo.fb d.Y (d.depth t) (t, x)‖ ≤ petty ∧
  ‖(Geo.fb d.Y (d.depth t) (t, x))⁻¹‖ ≤ petty ∧
  ‖d.B (t, x)‖ ≤ (petty ^ 10)⁻¹

structure DepthE : Prop extends Depth d where
  tape : ∀ t ∈ d.U, Geo.Tape (d.L.day t) d.Y (d.depth t) d.tier.G
  horiz : ∀ t ∈ d.U, Geo.RibbonH (d.L.day t) d.Y (d.depth t) d.tier.G
  cheap : ∀ t ∈ d.U, t ≤ d.done → ∀ x ∈ MovingDomain.fibre d.D t, d.Fine t x

/-- Zero skew action in the tangent block. -/
def Tangent (p : ST) :=
  ∀ i : Fin 3, i ≠ 2 → ∀ j : Fin 3, j ≠ 2 →
    ((MovingDomain.frame d.Y p)ᵀ * d.B p * MovingDomain.frame d.Y p) i j = 0

/-- Late frame in anchor directions. -/
def frameLate (p : ST) := MovingDomain.frame d.Y p * d.basis p.2

def beta (i : Fin 3) (p : ST) := d.frameLate p *ᵥ asymptoticUnitVec i

def axis (i : Fin 3) (p : ST) := d.basis p.2 *ᵥ asymptoticUnitVec i

/-- Spatial hypotheses for reanchoring in K. -/
structure AnchorK : Prop where
  basis : ∀ i : Fin 3, i ≠ 2 → MovingDomain.LineExtensionBound d.L (d.axis i) 1
  div : ∀ i : Fin 3, i ≠ 2 → MovingDomain.LineExtensionBound d.L
    (fun p => (MovingDomain.frame (d.axis i) p).trace) d.tier.G
  frame : ∀ t ∈ d.days, MovingDomain.LineExtensionBound (d.L.day t) d.frameLate d.tier.G
  inv : ∀ t ∈ d.days, MovingDomain.LineExtensionBound (d.L.day t)
    (fun p => (d.frameLate p)⁻¹) d.tier.G
  lip : ∀ t ∈ d.days, ∀ i : Fin 3, i ≠ 2 →
    (d.L.day t).Lips d.Y (d.beta i) d.tier.G
  lipDot : ∀ t ∈ d.days, ∀ i : Fin 3, i ≠ 2 →
    (d.L.day t).Lips d.Y (MovingDomain.dot (d.beta i)) d.tier.G
  grad : ∀ t ∈ d.days, ∀ i : Fin 3, i ≠ 2 →
    MovingDomain.LineExtensionBound (d.L.day t) (d.anchored i d.A) d.tier.G
  gradDot : ∀ t ∈ d.days, ∀ i : Fin 3, i ≠ 2 →
    MovingDomain.LineExtensionBound (d.L.day t) (d.anchored i (MovingDomain.dot d.A)) d.tier.G
  change : IsChange d.omega d.psi
  image : d.psi '' d.omega = d.omega
  last : ∀ x ∈ d.omega, d.psi x 2 = x 2
  size : ∀ x ∈ d.omega, JetBound {v | ‖cap d.tier.H d.tier.payZ v‖ ≤ 1}
    (fun y => d.psi y - d.psi x) x d.tier.H⁻¹
  sizeInv : ∀ x ∈ d.omega, JetBound {v : AsymptoticVector3 | ‖v‖ ≤ d.tier.H⁻¹ ∧ v 2 = 0}
    (fun y => Function.invFunOn d.psi d.omega y - Function.invFunOn d.psi d.omega x)
    x d.tier.H⁻¹

/-- Late columns and related properties. -/
structure Columns : Prop where
  simple : d.tier ≠ .K → d.psi = id
  tangent : ∀ p ∈ d.D, (d.tier = .E ∨ p.1 ∈ d.active) → d.Tangent p
  anchor : d.tier = .K → d.AnchorK
  body : ∀ x ∈ d.psi '' d.body, ∀ u : 𝓡, ‖u‖ ≤ d.tier.Z⁻¹ →
    x + u • asymptoticUnitVec 2 ∈ d.psi '' d.body

/-- Core geometry. -/
structure Climate : Prop where
  timing : d.Timing
  layout : d.Layout
  ribbon : d.Ribbon
  depth : d.tier = .E → d.DepthE
  weight : d.tier ≠ .E → ∃ w, d.Weight w
  columns : d.Columns

end ProbeBudget

end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
