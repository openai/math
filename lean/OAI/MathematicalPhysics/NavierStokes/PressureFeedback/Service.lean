module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sloop.Piece
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Base
public import OAI.Analysis.AsymptoticField.MovingDomain
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.ShortTimeLaunchEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.LaunchedEulerMotion
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CleatExposure
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Readout


open OAI.Analysis.AsymptoticField AnalyticDisc
open SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-! ## Geometry -/

namespace PressureFeedback.Sloop

open Analysis.AsymptoticField MovingDomain Asymptotic.Wind Cadence WindingPlacement BufferedCylinder
open Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-- A trajectory, in one section (= `PressureFeedback.SupplementaryPaths.Motion`). -/
abbrev Path := 𝓡 × AsymptoticVector3 → AsymptoticVector3

/-- Frame = spatial Jacobian. Normalize its columns by d, d, 1/d²
(more precisely: scale by a nonzero Col number of length d on the first two
columns, preserving determinant). -/
def normFrame (Y : Path) (d : ℝ) (p : 𝓡 × AsymptoticVector3) :=
  Geo.bar d (MovingDomain.frame Y p)

variable [w : Params]

abbrev timePrice := Real.exp (w.S 209.9)

/-- Time and label widths: test costs on derivatives of all
orders in these directions. -/
def levels (x z : ℝ) :=
  {t : 𝓡 | ‖t‖ ≤ timePrice⁻¹} ×ˢ window (x⁻¹) (z⁻¹)

/-- Bill of costs at one spacetime point: unit for position;
`l` for normalized frame (freeze depth d here), `n` for its inverse.
The first two bills are `JetBound`s: bounds including derivatives to
all orders. Rate x horizontally, z vertically. -/
structure Paid (Y : Path) (t : 𝓡) (p : AsymptoticVector3) (d x z l n : ℝ) : Prop where
  jet : JetBound (levels x z) Y (t, p) 1
  frame : JetBound (levels x z) (normFrame Y d) (t, p) l
  inv : ‖(normFrame Y d (t, p))⁻¹‖ ≤ n

abbrev secX := Real.exp (w.B 486)
abbrev touchX := Real.exp (w.B 434)
abbrev low := Real.exp (w.S 210.1)

/-- Low costs at section widths. -/
abbrev Low (Y : Path) (t : 𝓡) (p : AsymptoticVector3) (d z : ℝ) :=
  Paid Y t p d secX z low low

/-- Stability of normalized frames, through all pitch offsets
and through horizontal changes even at the aperture (as opposed to
section) width. -/
def Stable (Ω : Set AsymptoticVector3) (Y Y' : Path)
    (t : 𝓡) (p : AsymptoticVector3) (d z : ℝ) : Prop :=
  ∀ q ∈ Ω, q - p ∈ window (touchX⁻¹) (z⁻¹) →
    ‖normFrame Y d (t, p) - normFrame Y' d (t, q)‖ ≤ Real.exp (-w.B 400) ∧
    ‖normFrame (MovingDomain.dot Y) d (t, p) - normFrame
      (MovingDomain.dot Y') d (t, q)‖ ≤ Real.exp (-w.B 400)

abbrev paidX := Real.exp (0.091 * Cadence.delta)
abbrev paidOne := Real.exp (0.59004 * Cadence.delta)
abbrev paidBoth := Real.exp (0.88505 * Cadence.delta)

/-- Higher cost, narrower horizontal width. Besides individual
bounds, we have the crucial bound on the product of costs. -/
def Paired (Y : Path) (t : 𝓡) (p : AsymptoticVector3) (d z : ℝ) : Prop :=
  ∃ l ∈ Icc 1 paidOne, ∃ n ∈ Icc 1 paidOne,
    l * n ≤ paidBoth ∧ Paid Y t p d paidX z l n

variable [Day] [Act] [Encore] [Hall]

/-- Vertical rate for section estimates on this piece. -/
def secZ (i : ℕ) :=
  if i < t2.m then Real.exp (w.B 490) * R₂ i ^ 2
  else Real.exp (2 * Cadence.delta)

variable [Interlude] [LaunchLabels.Address]

/-- Frame bills for Y and stability between Y and Y'.

On the active lanes: low cost at depth `d₂` for that room
(`true` = B; `false` = A, which makes a deep dip). And the
estimates are stable room by room.
Everywhere (including gap passives!): low cost if outside the
dip, paired cost in any case. Use base depth (B). -/
structure Wear (Ω : Set AsymptoticVector3) (i : ℕ) (Y Y' : Path) (t : 𝓡) : Prop where
  active {b p} : p ∈ Ω ∩ lanes b → Low Y t p (d₂ b i t) (secZ i)
  shift {b p} : p ∈ Ω ∩ lanes b →
    Stable (Ω ∩ lanes b) Y Y' t p (d₂ b i t) (secZ i)
  flat : t ∉ Ioo dipStart dipEnd → ∀ p ∈ Ω, Low Y t p (d₂ true i t) (secZ i)
  warp {p} : p ∈ Ω → Paired Y t p (d₂ true i t) (secZ i)

abbrev tiny := Real.exp (-0.005 * Cadence.delta)

/-- Very close to the specified position, velocity and normalized frames. -/
structure Near (Y S : Path) (t : 𝓡) (p : AsymptoticVector3) (d : ℝ) : Prop where
  pos : ‖Y (t, p) - S (t, p)‖ ≤ tiny / d
  vel : ‖MovingDomain.dot Y (t, p) - MovingDomain.dot S (t, p)‖ ≤ tiny / d
  mat : ‖normFrame Y d (t, p) - normFrame S d (t, p)‖ ≤ tiny
  mat_dot : ‖normFrame (MovingDomain.dot Y) d (t, p) - normFrame (MovingDomain.dot S) d (t, p)‖ ≤ tiny

variable [LaunchDepth.Cabinet]

/-- Identify pure comparisons: in the regular part, for all labels;
in the neck, for active lanes. This is for the interpretation; while
the estimates go into proving `Wear`, downstream users of the service
need not use this explicit information. -/
structure Anchor (Ω : Set AsymptoticVector3) (i : ℕ) (Y : Path) (t : 𝓡) : Prop where
  early : t ∈ (LaunchDepth.Track.early t2) → ∀ p ∈ Ω,
    Near Y (Function.uncurry (S₂ i)) t p (d₂ true i t)
  neck {j b} : i = t2.m → j < reel.m → t ∈ reel.band j → ∀ p ∈ Ω ∩ lanes b,
    Near Y (Function.uncurry (reel.run j)) t p (d₂ b i t)

end PressureFeedback.Sloop

/-! ## Section motion -/

namespace PressureFeedback.VorticityClearance

open Analysis.AsymptoticField MovingDomain SupplementaryPaths Set Cadence PressureFeedback
open BufferedCylinder (Day Hall)
open scoped FastCol

open Repinning WindingPlacement

variable [Scale] [p : Params]

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
variable [Material.Farm] [LaunchLabels.Address]

/-- Solve on this label workspace. -/
abbrev workspace := yard 8

/-- Active lanes, both rooms. -/
abbrev front := workspace ∩ active

/-- The programmed incidence. -/
def breeze [Interlude] (i : ℕ) (t : 𝓡) := VJet.ceval (Sloop.cmd i t)

variable [Interlude] [LaunchDepth.Cabinet] [ReferenceMotion.Plate]

abbrev cold := Real.exp (-0.27 * Cadence.delta)

/-- At a fixed offset.

Euler motion launched with momentum π along the third axis,
with this incidence, no forcing. Anchor estimates. And time-jet caps
for motion and vorticity along the motion, for use in weather accounting
(`cold` a gain). -/
structure Stamped (i : ℕ) (π : AsymptoticVector3 → 𝓡) (Y : SupplementaryPaths.Motion) : Prop where
  run : LaunchedMotion (Sloop.piece i) workspace sparkCore (t2.start i) (gate₂ i)
    π Y (breeze i) 0
  anchor {t} : t ∈ Sloop.piece i → Sloop.Anchor workspace i Y t
  coldY : Batched (Sloop.piece i ×ˢ workspace) Y 1
  coldCurl : Batched (Sloop.piece i ×ˢ workspace) (MovingDomain.curlY Y (MovingDomain.dot Y)) cold

/-- Analytic dependence of motion and vorticity along a unit disc. -/
structure Trail (D : Set (𝓡 × AsymptoticVector3)) (Y : 𝓡 → SupplementaryPaths.Motion) : Prop where
  y : ∀ q ∈ D, Disc (fun z => Y z q)
  curl : ∀ q ∈ D, Disc (fun z => MovingDomain.curlY (Y z) (MovingDomain.dot (Y z)) q)

end PressureFeedback.VorticityClearance

/-! ## Aperture and full specification -/

namespace PressureFeedback.Sloop
open Analysis.AsymptoticField MovingDomain Asymptotic.Wind Cadence WindingPlacement BufferedCylinder
open VorticityClearance NonlinearStack Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-- Launch curl may be supported only in room B. -/
lemma spark_lanes [LaunchLabels.Address] [Day] [Act] [Material.Farm] :
    sparkCore ⊆ lanes true :=
  fun _ h => Fans.fan_mono (by norm_num) h.2

variable [Params] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
variable [Day] [Act] [Encore] [Hall]

/-- A time slice's aperture receipt, on a chosen label range.
We ask for this on active lanes. -/
structure Tack (b : Banner I J) (Ω : Set AsymptoticVector3) (i : ℕ) (Y : Yaw I → Path)
    (t : 𝓡) : Prop where
  pos : Good b Ω (secZ i) (fun σ => MovingDomain.freeze (Y σ) t)
  rigged {Z} : secZ i ≤ Z → R₂ i ^ 3 * rate 490 ≤ Z →
    Rigged b Ω Z (fun σ => MovingDomain.freeze (Y σ) t)

variable [LaunchLabels.Address]

abbrev exitRate := Real.exp (1.103 * Cadence.delta)

/-- Handoff on the last piece: a relabeling displacement,
with a better vertical rate and a third-direction derivative bound.
The solve itself continues on a collar beyond the handoff. -/
structure Exit (b : Banner I J) (Ω : Set AsymptoticVector3) (Y : Yaw I → Path)
    (w : VorticityClearance.Field I AsymptoticVector3) : Prop where
  run (σ) : EqOn (MovingDomain.freeze (Y σ) t1.launch)
    (fun p => gate₁ 0 (p + w σ p)) Ω
  good : Good b Ω exitRate w
  size (σ) : ∀ x ∈ Ω, ‖w σ x‖ ≤ rate 493 / R₁ 0
  vert (σ) : ∀ x ∈ Ω, ‖w σ x 2‖ ≤ rate 493 / R₁ 0 ^ 4
  slope (σ) : ∀ x ∈ Ω, ‖dirDerivWithin univ (asymptoticUnitVec 2)
    (w σ) x‖ ≤ Real.exp (0.736 * Cadence.delta)

/-- Output on launch input p. -/
structure Reply (I : Type) where
  Y : ℕ → Yaw I → Path
  w : VorticityClearance.Field I AsymptoticVector3

variable [Interlude] [LaunchDepth.Cabinet]
  [ReferenceMotion.Plate] [Material.Farm]

/-- Successful reply to launch p (all offsets). -/
structure Served (b : Banner I J) (p : VorticityClearance.Field I 𝓡) (r : Reply I) : Prop where
  stamp {i} : i ≤ t2.m → ∀ σ, Stamped i (p σ) (r.Y i σ)
  wear {i} : i ≤ t2.m → ∀ σ τ, ∀ t ∈ piece i, Wear workspace i (r.Y i σ) (r.Y i τ) t
  reg {i} : i ≤ t2.m →
    RegularOn (Function.uncurry (r.Y i)) (univ ×ˢ piece i ×ˢ workspace)
  tack {i} : i ≤ t2.m → ∀ t ∈ piece i, Tack b front i (r.Y i) t
  exit : Sloop.Exit b workspace (r.Y t2.m) r.w

/-- Analytic dependence along a unit disc. -/
structure Family (r : 𝓡 → Reply I) : Prop where
  trail {i} : i ≤ t2.m → ∀ σ,
    Trail (piece i ×ˢ workspace) (fun z => (r z).Y i σ)
  exit (σ) : ∀ x ∈ workspace, Disc (fun z => (r z).w σ x)

/-- Section, geometry and aperture requests, and preservation
of analytic discs. -/
structure Service (b : Banner I J) (r : VorticityClearance.Field I 𝓡 → Reply I) : Prop where
  serves {p} : LaunchBounds b p → Sloop.Served b p (r p)
  plot {p : 𝓡 → VorticityClearance.Field I 𝓡} : (∀ z, ‖z‖ < 1 → LaunchBounds b (p z)) →
    (∀ σ x, Disc (fun z => p z σ x)) → Family (r ∘ p)

/-- The short solver on the second regular winding and neck, up through
the overlap with the long solver at reactivation. For every waxing
on a given ticket we deliver motion on all pieces (separately), all offsets.
Includes analytic dependence. -/
class EarlySolver : Prop where
  service : ∀ {I : Type} [Fintype I] [DecidableEq I] {J} {b : Banner I J},
    Ticket b → b.W = workspace → ∃ r, Sloop.Service b r

end PressureFeedback.Sloop

end

end OAI.MathematicalPhysics.NavierStokes
