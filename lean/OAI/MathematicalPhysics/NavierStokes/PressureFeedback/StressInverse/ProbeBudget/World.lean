module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Climate
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Receipt
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Timing
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.MomentAPI
public import OAI.Analysis.AsymptoticField.SpacetimeDerivativeBounds
public import OAI.Analysis.AsymptoticField.Flow.Definition


open OAI.Analysis.AsymptoticField Flow
open SeparatedParameters OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.StressInverse

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

namespace ProbeBudget

open Moments

variable [Scale] [p : Params] (d : ProbeBudget)

section Station

open Slot

/-- Priced probes, stability point and incident atmosphere.

`core`: contains background vorticity and sites for impulse and cloaking.
For divergence solutions we may enlarge from core to body. Atlas
tubes are in physical space. -/
structure Station (core : Set AsymptoticVector3)
    (Γ Γ' : Profile) (q : 𝓡 → AsymptoticVector3) (w : 𝓡 → ℝ)
    (h j : Ports.Line) : Prop where
  core_subset : core ⊆ d.body
  closed : IsClosed core
  prices : Prices d.tier.G d.days w
  span : ∀ t ∈ d.days, d.clock.span t < w t
  variable_width : ∀ t ∈ d.days, ∀ s, d.clock.same t s → w t = w s

  atlas : Atlas d.tier.G d.days w False Γ'
  covers : ∀ t ∈ d.days,
    MovingDomain.freeze d.Y t '' core ⊆ tube (d.tier.G ^ 100)⁻¹ Γ' t
  outer : ∀ t ∈ d.days,
    tube d.tier.G⁻¹ Γ' t ⊆ MovingDomain.freeze d.Y t '' d.body

  stage : Stage d.tier.G Ports.exposure w True Γ
  inner : ∀ t ∈ Ports.exposure, tube d.tier.G⁻¹ Γ t ⊆ MovingDomain.freeze d.Y t '' core

  parcel : RegularOn q d.days
  paid : ∀ t ∈ d.days, Paid True (steps (w t)) 1 q t d.tier.G
  buffer : ∀ t ∈ d.days,
    Metric.closedBall (q t) d.tier.G⁻¹ ⊆ MovingDomain.freeze d.Y t '' core

  velocity : ∀ t ∈ d.days,
    MovingDomain.Velocity d.omega core (MovingDomain.freeze d.Y t)
      (MovingDomain.freeze (MovingDomain.dot d.Y) t)
      (Ports.incident h j t ∘ MovingDomain.freeze d.Y t)
  stable : ∀ a ∈ d.days, ∀ b ∈ d.days,
    LinStable (clin (fun t => regField (h t)) q) a b d.tier.G

end Station

/-- Aperture, clearance and position costs. -/
structure Look [Return.Baseline] : Prop where
  back : TwoRegionControl.tBack ≤ d.pier
  safe : ∀ z ∈ d.D, Repinning.Safe z.1 (d.Y z)
  clear : ∀ t ∈ Ports.exposure, ∀ x ∈ d.omega,
    1 ≤ ‖position t (d.Y (t, x))‖
  hist : MovingDomain.PathExtensionBound d.dial.clock d.fade d.tier.G
  mute : ∀ t ∈ Ports.hours, t < d.launch → d.fade t = 0
  full : ∀ t ∈ d.days, d.fade t = 1
  label : ∀ z ∈ d.D, ‖z.2‖ ≤ Real.exp (p.B 290)
  shift : ∀ z ∈ d.D, d.pier ≤ z.1 → ∀ v, ‖d.L.cap z.1 v‖ ≤ 1 →
    ‖MovingDomain.frame d.Y z *ᵥ v‖ ≤ (bill d.tier.G)⁻¹

/-- P can maneuver a little in the body. -/
def Room : Prop :=
  ∀ t ∈ d.days, ∀ x ∈ MovingDomain.freeze d.Y t '' d.body,
    Metric.closedBall x d.tier.G⁻¹ ⊆ MovingDomain.freeze d.Y t '' d.body

section Circle

/-- Equation and projection of an impulse use the larger disk Δ
and the label fields already in Desk (including their *values* on Δ).
Here all compact-containment markers are in labels. -/
structure Circle (I : Set 𝓡) (Δ : Set AsymptoticVector3)
    (m : Vec) (g : AsymptoticVector3 → 𝓡) : Prop where
  change : MovingDomain.Delta d.D d.K d.Y d.circleV 0 (-MovingDomain.sdivY d.Y d.circleS)
  starts : MovingDomain.Starts d.D d.Y d.circleV d.launch (vertical g)
  column : ∀ p ∈ d.D,
    (d.circleS p * ((MovingDomain.frame d.Y p)⁻¹)ᵀ) *ᵥ asymptoticUnitVec 2 = 0
  loan : MovingDomain.LineExtensionBound d.L d.circleV d.tier.resolution
  hasLineExtensionBound_stress : MovingDomain.HasLineExtensionBound d.L d.circleS

  -- Launch and filtering
  filed : MovingDomain.HasLineExtensionBound (space d.tier.H (d.z d.launch)) g
  support : Function.support g ⊆ d.disk
  curl : Function.support (ccurl univ (vertical g)) ⊆ MovingDomain.fibre d.K d.launch
  filter_disk : ∀ x ∈ Function.support g ∪ MovingDomain.fibre d.K d.launch, ∀ u : 𝓡,
    ‖u‖ ≤ pRate⁻¹ → x + u • asymptoticUnitVec 2 ∈ d.disk
  filter_marker : ∀ x ∈ MovingDomain.fibre d.K d.launch, ∀ u : 𝓡,
    ‖u‖ ≤ pRate⁻¹ → x + u • asymptoticUnitVec 2 ∈ MovingDomain.fibre d.K d.launch

  -- Disk through pier
  times : d.U ∩ Iic d.pier ⊆ I
  workspace : d.era ⊆ Δ
  inset : MovingDomain.Inset Δ d.disk
  move : MovingDomain.Move (I ×ˢ Δ) d.Y
  inside_stress : MovingDomain.Inside (I ×ˢ Δ) (I ×ˢ MovingDomain.fibre d.K d.launch) d.circleS
  inside_skew : MovingDomain.Inside (I ×ˢ Δ) (I ×ˢ MovingDomain.fibre d.K d.launch) d.B
  cheap : ∀ t ∈ I, t ∈ d.U → ∀ x ∈ Δ, d.Fine t x

  reg : RegularOn m (I ×ˢ Δ)
  inside : MovingDomain.Inside (I ×ˢ Δ) (I ×ˢ d.disk) m
  project : ∀ t ∈ I, ∀ x ∈ Δ,
    NearlyInternal.cLeray (MovingDomain.put Δ (MovingDomain.freeze d.Y t)
      (MovingDomain.freeze m t)) (d.Y (t, x)) =
      d.circleV (t, x)
  evolution : ∀ p ∈ I ×ˢ Δ,
    MovingDomain.dot m p + (d.A p)ᵀ *ᵥ m p =
      d.B p *ᵥ d.circleV p - MovingDomain.sdivY d.Y d.circleS p
  start : ∀ x ∈ Δ, (MovingDomain.frame d.Y (d.launch, x))ᵀ *ᵥ m (d.launch, x) = vertical g x
  end_bound : ∀ x ∈ Δ, ‖(MovingDomain.frame d.Y (d.pier, x))ᵀ *ᵥ m (d.pier, x)‖ ≤ d.tier.G

end Circle

structure World [Return.Baseline] : Prop extends d.Climate where
  look : d.Look
  station : ∃ core Γ Γ' q w h j, d.Station core Γ Γ' q w h j
  room : d.tier = .P → d.Room
  circle : d.tier = .E → ∃ I Δ m g, d.Circle I Δ m g
  no_circle : d.tier ≠ .E → d.circleV = 0 ∧ d.circleS = 0

end ProbeBudget

end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
