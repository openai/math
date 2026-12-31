module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.SchedStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.TubeBasic


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder

open Analysis.AsymptoticField Asymptotic.Wind Set Metric
open scoped FastCol Matrix

variable [Scale]

/-! ## Compact data packet -/

/-- Packet for passing from root motion to tail.

In cylinder coordinates (the control map has been removed), **after**
any change due to the moving horizontal frame. The packet includes
physical vorticity and stress fields in these labels (`raw`), plus:
* an impulse (`momentum`), planar in the launch application;
* an alternative normalization of the stress force.

There are two uses:
1. At the beginning of the open product of RT.r2 (see also RT.r5),
to pass data for a launch at the first node of the tail. There
the impulse is planar, the weighted tangents are horizontal, and
we have conormal (probe/`Disc`) regularity.
2. At arbitrary visits to the first-node loop, to compare histories with
different choices of the angle, using invariance in the tail. For this
use we do *not* need planarity or conormal estimates.
-/
structure Wire where
  raw : Raw
  momentum : AsymptoticVector3 → AsymptoticVector3
  /-- Scaled stress weight including a length factor for normalization. -/
  weight : AsymptoticVector3 → 𝓡
  /-- Normalized tangent; away from the support of stress may be zero. -/
  tangent : AsymptoticVector3 → AsymptoticVector3
  /-- Denominator companion; one away from the packet. -/
  guard : AsymptoticVector3 → 𝓡

namespace Wire

/-- Convenient bundle at each point; subtract one so everything here
is supported in a cylinder. -/
def pack (f : Wire) (x : AsymptoticVector3) :=
  (f.raw x, f.momentum x, f.weight x, f.tangent x, f.guard x - 1)

/-- Buffer allows the frame shift and the potential construction. -/
def box (T : Tube) : Set AsymptoticVector3 := cylinder (2 * fixed T.R) 1

lemma box_space (T : Tube) : box T ⊆ T.space :=
  fun _ hx => Tube.mem_space T (mem_axial_of_abs (hx.1.trans (by norm_num))) hx.2

variable (T : Tube) (f : Wire)

def slope [Params] (x : AsymptoticVector3) : ℝ :=
  dn (-0.002) / T.depthCost x

/-- Bounds and compatibility without using symmetry or planarity. -/
structure Good [Params] : Prop where
  reg : Regular f.pack
  support : Function.support f.pack ⊆ box T
  jet (x) : JetBound (closedBall 0 (dn (-1000))) f.pack x (dn 5)
  curl : ccurl univ f.momentum = f.raw.ω
  compatible (x) :
    f.weight x • f.tangent x = ((f.raw.a x) ^ 2) • f.raw.W x
  nonneg (x) : 0 ≤ f.weight x
  safe (x) : f.raw.a x ≠ 0 →
    dn (-250) ≤ ‖f.raw.W x‖ ∧ f.guard x = 0
  inactive (x) : f.raw.a x = 0 → f.weight x = 0
  norm (x) : max ‖f.tangent x‖ ‖f.guard x‖ = 1
  omega (x) : ‖f.raw.ω x‖ ≤ dn 2e-22
  mom (x) : ‖f.momentum x‖ ≤ dn 2e-22
  shallow_omega {x} : x ∈ T.space → ‖f.raw.ω x 2‖ ≤ slope T x
  shallow_tangent {x} : x ∈ T.space → ‖f.tangent x 2‖ ≤ slope T x

/-- Extra output for launching at the first node. -/
structure Planar : Prop where
  vertical (x) : hor (f.momentum x) = 0
  tangent_horizontal (x) : f.tangent x 2 = 0
  raw_horizontal (x) : f.raw.W x 2 = 0
  div (x) : cdiv univ (fun y => f.weight y • f.tangent y) x = 0
  along {x} : x ∈ T.space → Disc (fun z => f.pack (T.around z x))

def Plot (w : 𝓡 → Wire) : Prop := ∀ x : AsymptoticVector3, Disc (fun z => (w z).pack x)

end Wire

/-! ## Physical evolution -/

variable [Params]

namespace Motif

variable (M : Motif) (d : Dial) (T : Tube) (s : Straight)

/-- Default phase, canonical run. -/
def frame (t : 𝓡) : Frame where
  tube := T
  stage := (M.drive d).stage t
  state := M.run d T s t
  phase := 0

/-- Canonical physical output. -/
def raw (t : 𝓡) : Raw := (M.frame d T s t).raw

end Motif

/-! ## Alias input -/

namespace Kit

variable (K : Kit)

/-- Match a wire in cylinder coordinates to physical data at root. -/
def Boundary (w : Wire) (r : Raw) : Prop :=
  ∀ x : AsymptoticVector3, r (K.root x) =
    (jacobianWithin univ K.root x *ᵥ w.raw.ω x, jacobianWithin univ K.root x *ᵥ w.raw.W x, w.raw.a x)

/-- A candidate solution through a shallow tail visit,
starting from given wire data. -/
structure Shows (w : Wire) (δ μ τ : 𝓡) (C : ℝ)
    (S : Set 𝓡) (f : 𝓡 → Raw) : Prop where
  isOpen : IsOpen S
  span : Icc 0 K.dur ⊆ S
  picture : Raw.Picture S (K.loop δ).prog (fun _ => μ) (fun _ => τ) C f
  confined : Raw.Confined S f
  start : K.Boundary w (f 0)

/-- Tiny-clock alias property. -/
def Alias (T : Tube) (τ : 𝓡) : Prop :=
  ∃ C : ℝ, ∃ r > (0 : ℝ),
    ∀ μ : 𝓡, ‖μ‖ < r → ∀ w : Wire, w.Good T →
      ∀ δ ∈ phases, ∀ δ' ∈ phases,
      ∃ S f S' g,
        K.Shows w δ μ τ C S f ∧ K.Shows w δ' μ τ C S' g ∧
        f K.dur = g K.dur

end Kit

/-! ## Launch wire -/

namespace Seam

/-- Read with idle play. -/
def still (T : Tube) (X : State) (δ : 𝓡) : Frame :=
  ⟨T, ⟨Prod.snd, 0⟩, X, δ⟩

/-- Instantaneous physical fields in this game of pretend. -/
def view (T : Tube) (X : State) (δ : 𝓡) : Raw :=
  (still T X δ).raw

/-- Rectangular support size. -/
def edge (T : Tube) : 𝓡 := 1.2 * fixed T.R

end Seam

namespace Wire

/-- Scale used for stress normalization, in moving frame. -/
def length (x : AsymptoticVector3) := csqrt (radSq x + dscale (-250) ^ 2)

/-- Normalization by a scalar at each point. -/
def dress (r : Raw) (p : AsymptoticVector3 → AsymptoticVector3)
    (k g : AsymptoticVector3 → 𝓡) : Wire where
  raw := r
  momentum := p
  weight x := (r.a x) ^ 2 * k x
  tangent x := (k x)⁻¹ • r.W x
  guard x := 1 - g x

/-- Axial impulse component. -/
def axialPotential (T : Tube) (r : Raw) (x : AsymptoticVector3) : 𝓡 :=
  intervalIntegral (-Seam.edge T) (x 0) (fun y => -r.ω (Function.update x 0 y) 1)

/-- At a state with no horizontal frame shift and horizontal vorticity. -/
def centered (T : Tube) (s : Straight) (r : Raw) : Wire :=
  dress r (fun x => ![0, 0, axialPotential T r x]) length s.g

end Wire

/-- The wire at the launching endpoint. -/
def Booking.launchWire (B : Booking) (K : Kit) (d : Dial) (T : Tube) (s : Straight) :=
  Wire.centered T s (Seam.view T (B.M.run d T s K.start) 0)

end HarmonicTransfer.BufferedCylinder

end

end OAI.MathematicalPhysics.NavierStokes
