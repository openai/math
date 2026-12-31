module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Wave
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Fast.Cache
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget
public import OAI.Analysis.AsymptoticField.MovingDomain.LinearizedEuler
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Ledger


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.NormEstimates
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped MovingDomain

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.StressInverse

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [Params]

/-- Candidate's station variables: actual Eulerian velocity change at
the reference positions, vertical launch coefficient, circle
coefficient, port pack. -/
abbrev Pose := Vec × (AsymptoticVector3 → 𝓡) × 𝓡 × Repinning.Pack

namespace Pose

variable (x : Pose)

abbrev v := x.1
abbrev p := x.2.1
abbrev α := x.2.2.1
abbrev b := x.2.2.2

end Pose

/-- Defect variables: raw force, rough stress, body stress, circle
coefficient (also charged as prestress), bridge demand. -/
abbrev Defect := Vec × Stress × Stress × 𝓡 × Repinning.Pack

namespace Defect

variable (x : Defect)

abbrev f := x.1
abbrev S := x.2.1
abbrev T := x.2.2.1
abbrev X := x.2.2.2.1
abbrev b := x.2.2.2.2

end Defect

/-- Receipts: Euler curls, circle coefficient, bridge bill including
repin. All coordinates (including off-domain, using trimming or cut to
zero) matter, so matching is literal equality. -/
abbrev Receipt := Vec × 𝓡 × Repinning.Pack

/-- Vertical covector. -/
def vertical (p : AsymptoticVector3 → 𝓡)
    (x : AsymptoticVector3) := p x • asymptoticUnitVec (2 : Fin 3)

namespace ProbeBudget
variable (d : ProbeBudget)

/-- Incident field for a pack. -/
def incident (b : Repinning.Pack) (p : ST) := b.incident p.1 (d.Y p)

/-- Kinematic and pin conditions only, not a force law, port
redemption, or budget constraint. In particular in P and K we price
*increments* with p = 0; the center of a ball may have p ≠ 0. -/
structure Valid (x : Pose) : Prop where
  current : MovingDomain.Current d.D d.K d.Y x.v (d.incident x.b)
  start : MovingDomain.Starts d.D d.Y x.v d.launch (vertical x.p)
  pin : Repinning.Pin d.dial x.b

/-- Compose a receipt from force, coefficient and bridge demand. -/
def read (f : Vec) (α : 𝓡) (b : Repinning.Pack) : Receipt :=
  (d.D.indicator (MovingDomain.curlY d.Y f), α, b)

/-- Raw receipt. -/
def raw (f : Vec) := d.read f 0 0

/-- Receipt for a stress. -/
def stress (S : Stress) := d.raw (-MovingDomain.sdivY d.Y S)

/-- Rough + circle prestress. -/
def combined (x : Defect) := x.S + x.X • d.circleS

/-- Presenting a defect. -/
def σ (x : Defect) : Receipt :=
  d.read x.f x.X x.b + d.stress (d.combined x) + d.stress x.T

/-- Self-field of the station's velocity change as seen with the
reader aperture. Subtracts the self-field of the circle credit:
that part has its own accounting. -/
def selfField (x : Pose) : TwoRegionControl.Wind :=
  fun t y => d.fade t • MovingDomain.glow d.D d.Y (x.v - x.α • d.circleV) (t, y)

/-- Measured receipt for an actual pose, including repin and station
diagnostic with station self-field deducted. -/
def ρ [Return.Baseline] (x : Pose) : Receipt :=
  d.read (MovingDomain.recoil d.Y x.v) x.α
    (x.b.r, Repinning.request x.b - Repinning.emit (d.selfField x))

/-! ## Prices for individual components -/

/-- Budget for raw forces. Until late, a tiny price. -/
structure Raw (f : Vec) (A : ℝ) : Prop where
  loan : MovingDomain.LineExtensionBound d.L f A
  inside : MovingDomain.Inside d.D d.K f
  early : ∀ t ∈ d.U, t ∉ d.late → MovingDomain.LineExtensionBound (d.L.day t) f (d.tier.tiny * A)
  lit : d.Starry f

/-- Circle coefficient allowance, same on both sides of a receipt. -/
structure Alpha (X : 𝓡) (A : ℝ) : Prop where
  size : ‖X‖ ≤ weight * A
  zero : d.tier ≠ .E → X = 0

/-- Rough stress budget; in E includes circle allowance with
pointwise weighted cancellation through the pier. -/
structure Rough (S : Stress) (X : 𝓡) (A : ℝ) : Prop where
  alpha : d.Alpha X A
  loan : MovingDomain.LineExtensionBound d.L S A
  inside : MovingDomain.Inside d.D d.K S
  late : d.tier ≠ .E → MovingDomain.Inside d.D d.roof S
  weighted : d.tier = .E → ∀ p ∈ d.D, p.1 ≤ d.pier →
    ‖deviator (S p + X • d.circleS p)‖ ≤ (weight / (d.depth p.1) ^ 4) * A
  small : d.tier = .P → MovingDomain.LineExtensionBound d.L S (refinement * A)

/-- P body stress budget: tall, in body only. -/
structure Body (T : Stress) (A : ℝ) : Prop where
  loan : MovingDomain.LineExtensionBound d.L T A
  inside : MovingDomain.Inside d.D d.floor T
  tall : d.tier = .P → MovingDomain.LineExtensionBound d.paid T A
  zero : d.tier ≠ .P → EqOn T 0 d.D

/-- Velocity budget. -/
structure Speed (v : Vec) (A : ℝ) : Prop where
  loan : MovingDomain.LineExtensionBound d.L v (d.tier.speed * A)
  lit : d.Starry v

/-- Launch budget. For E, disk support and more tightly supported
curl. -/
structure Height (p : AsymptoticVector3 → 𝓡) (A : ℝ) : Prop where
  loan : MovingDomain.LineExtensionBound (space d.tier.H pRate) p (pPrice * A)
  support : Function.support p ⊆ d.disk
  curl : Function.support (ccurl univ (vertical p)) ⊆ MovingDomain.fibre d.K d.launch
  zero : d.tier ≠ .E → p = 0

end ProbeBudget


open Slot (phi highPort)

/-- One channel per coordinate of the port jet. -/
abbrev Note := Fin (Module.finrank ℝ (VJet Slot.highPort))

def note (i : Note) : Ports.Jet := fixed (Module.finBasis ℝ (VJet Slot.highPort) i)

abbrev Masks := Note → Stress
abbrev Waves := Note → (𝓡 → 𝓡)

def broadcast (m : Masks) (w : Waves) (p : ST) : AsymptoticMatrix3 := ∑ i, w i p.1 • m i p

abbrev Tier.inkPrice (s : Tier) := s.fee 308.1 339.1 542.1

def low : 𝓡 := Slot.phi 0.0034

namespace ProbeBudget
variable (d : ProbeBudget)

def high := Slot.phi (d.dial.stop - Ports.spacer / 2)

/-- Ping, taking label-space momentum as input. -/
def ping (v : Vec) (t : 𝓡) :=
  Repinning.ping t (MovingDomain.put (MovingDomain.fibre d.D t)
    (MovingDomain.freeze d.Y t) (MovingDomain.freeze v t))

/-- The Mask property used by RI. The actuator side will use further
properties such as aperture support. -/
structure Mask (m : Stress) (b : Ports.Jet) : Prop where
  loan : MovingDomain.LineExtensionBound d.L m d.tier.inkPrice
  inside : MovingDomain.Inside d.D d.K m
  div : MovingDomain.LineExtensionBound d.L (MovingDomain.sdivY d.Y m) d.tier.inkPrice
  ping : ∀ t ∈ Icc low d.high, d.ping (-MovingDomain.sdivY d.Y m) t = b

def Masked (m : Masks) := ∀ i, d.Mask (m i) (note i)

def Fast (w : Waves) : Prop :=
  ∀ i, Orr.Crest d.dial.beacon⁻¹ d.tier.tall low d.high (w i) d.tier.diagnose

/-- Ordinary command property. Rates of the paid ledger on active
times; in the K case we additionally record a first derivative
bound in anchor directions. -/
structure Slow (S : Stress) : Prop where
  loan : MovingDomain.LineExtensionBound d.L S d.tier.issue
  paid : MovingDomain.LineExtensionBound d.paid S d.tier.issue
  dot : MovingDomain.LineExtensionBound d.paid (MovingDomain.dot S) (d.tier.smooth * d.tier.issue)
  inside : MovingDomain.Inside d.D d.floor S
  symm : ∀ p ∈ d.D, (S p).IsSymm
  trace : ∀ p ∈ d.D, (S p).trace = 0
  anchor : d.tier = .K → ∀ i,
    MovingDomain.LineExtensionBound d.paid (d.anchored i S) (d.tier.Z * d.tier.issue)

end ProbeBudget

end PressureFeedback.StressInverse

/-!
## Optional instance cache

```
open scoped AsymptoticField.FastCol AsymptoticField.FastMatrix PressureFeedback.Repinning.Fast PressureFeedback.StressInverse.Fast Matrix Matrix.Norms.Elementwise
```

Reducible aliases of instances, as in `FastCol`.
If elaboration is slow compare enabling/disabling the cache scopes.
This cache helps especially with transactions (many operations on
receipts and defects). Requires using the elementwise norm on Mc3.
-/

namespace PressureFeedback.StressInverse.Fast

open Analysis.AsymptoticField
open scoped FastCol FastMatrix Repinning.Fast Matrix Matrix.Norms.Elementwise

variable [Scale] [Params]

fast_instances Vec [AddCommGroup, AddCommMonoid, Module 𝓡,
  Zero, Add, Sub, Neg, SMul 𝓡, TopologicalSpace]
fast_instances Stress [AddCommGroup, AddCommMonoid, Module 𝓡,
  Zero, Add, Sub, Neg, SMul 𝓡, TopologicalSpace]
fast_instances Receipt [AddCommGroup, AddCommMonoid, Module 𝓡,
  Zero, Add, Sub, Neg, SMul 𝓡, TopologicalSpace]
fast_instances Pose [AddCommGroup, AddCommMonoid, Module 𝓡,
  Zero, Add, Sub, Neg, SMul 𝓡, TopologicalSpace]
fast_instances Defect [AddCommGroup, AddCommMonoid, Module 𝓡,
  Zero, Add, Sub, Neg, SMul 𝓡, TopologicalSpace]

end PressureFeedback.StressInverse.Fast

end

end OAI.MathematicalPhysics.NavierStokes
