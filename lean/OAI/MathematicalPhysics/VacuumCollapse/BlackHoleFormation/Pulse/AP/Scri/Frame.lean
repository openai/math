module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchNews
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# AP cuts and marked news

A bridge relates the late AP frame to the round marking of past null
infinity. It allows a fixed dilation of physical units, a conformal
transformation of the sphere, and an origin offset on each generator.
Unlike the individual AP cuts, which sweep through a train of dipolar
lapse profiles, the bridge is fixed once for all.

The marking uses *negative* advanced time as cylinder coordinate, following
`News`. The geometric shear there is half the AP screen derivative,
after transporting and adjusting units and cuts (`aimed`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri

open scoped Extensions.Matrix

sb_fix_matrix
set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Set
open scoped ComplexConjugate ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open Filter
open Kerr (x polar ang)
open scoped Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise Topology

/-! ## Sweeping cuts -/

/-- Regular globally increasing sweep of past null infinity by cuts.
`T` is an ℓ ≤ 1 translation at each time and `L` its derivative. -/
structure Sweep (T L : Tilt) : Prop where
  cdL : ContDiff ℝ ∞ L
  pos (v) {N} : N ∈ News.sky → 0 < aim (L v) N
  deriv (v : ℝ) : HasDerivAt T (L v) v
  early : L =ᶠ[atBot] level
  late : L =ᶠ[atTop] level

def straight : Tilt := fun v => (v, 0)

/-- Inverse sweep time on a generator `N`. -/
def readout (T : Tilt) (t : ℝ) (N : V 3) : ℝ :=
  Classical.epsilon fun v => aim (T v) N = t

/-! ## Angle tensors -/

/-- Angular projector. -/
def screen (N : V 3) : Mat 3 3 := 1 - Matrix.vecMulVec N N

/-- Convert an angular tensor to spin-two (automatically reads
just its tangential trace-free symmetric part). -/
def pack (u : Q) (m : Mat 3 3) : ℂ :=
  ∑ i, ∑ j, m i j * dyad u (Pi.single i 1) * dyad u (Pi.single j 1)

def unpack (u : Q) (s : ℂ) : Mat 3 3 :=
  Matrix.of fun i j => 2 * (s * conj (dyad u (Pi.single i 1) * dyad u (Pi.single j 1))).re

/-- Ambient Hessian; under `pack`, gives also the intrinsic Hessian spin. -/
def ahess (f : V 3 → ℝ) (N : V 3) : Mat 3 3 :=
  Matrix.of fun i j => pd i (pd j f) N

/-! ## Bridge -/

structure Bridge where
  /-- AP length unit in marking units. -/
  R : ℝ
  /-- Angular map, AP angles to marking angles. -/
  turn : V 3 → V 3
  /-- Length factor of the angular map. -/
  ratio : V 3 → ℝ
  /-- Offset, in marking units. -/
  off : V 3 → ℝ

namespace Bridge

variable (B : Bridge)

/-- Angular differential. -/
def jac (N : V 3) : Mat 3 3 := jacmat B.turn N * screen N

structure Good : Prop where
  unit : 0 < B.R
  diffeo : News.SkyDiffeo B.turn
  pos {N} : N ∈ News.sky → 0 < B.ratio N
  cd_ratio {N} : N ∈ News.sky → ContDiffAt ℝ ∞ B.ratio N
  cd_off {N} : N ∈ News.sky → ContDiffAt ℝ ∞ B.off N
  conformal {N} : N ∈ News.sky →
    (B.jac N)ᵀ * B.jac N = B.ratio N ^ 2 • screen N

/-- AP true time `t` at angle `N`, mapped to marking cylinder. -/
def send (t : ℝ) (N : V 3) : V 4 :=
  tx (B.off N - B.R * B.ratio N * t) (B.turn N)

/-- From AP cut time on a sweep, in spin coordinates. -/
def cast (T : Tilt) (p : Sky) : V 4 :=
  B.send (tilt T p) (n p.2)

/-- AP true time as a function of AP direction, on a marking cut `t`. -/
def decode (t : ℝ) (N : V 3) : ℝ :=
  (B.off N - t) / (B.R * B.ratio N)

/-- AP angle belonging to a point on the cylinder. -/
def ray (p : V 4) : V 3 :=
  Classical.epsilon fun N => N ∈ News.sky ∧ B.turn N = dir (sp p)

/-- AP cut time. -/
def whenCut (T : Tilt) (p : V 4) : ℝ :=
  readout T (B.decode (p 0) (B.ray p)) (B.ray p)

/-- From marking cylinder to AP chart. -/
def mark (T : Tilt) (p : V 4) : V 4 :=
  polar (B.whenCut T p) 0 (B.ray p)

/-- AP defining function, in marked units. -/
def scale (z : V 4) : ℝ := x z / B.R

/-- Linear pull of a marked shear field (or difference of two). -/
def via (σ : News) (T : Tilt) : Beam := fun p =>
  let N := n p.2
  pack p.2 ((B.jac N)ᵀ * σ (B.cast T p) * B.jac N) / (B.R * B.ratio N : ℝ)

/-- Convert marked shear to AP shear. For a comparison of cuts, in addition
to the homogeneous conformal law there is an inhomogeneous Hessian of the
marking cut function. The sweep enters only through evaluation: the other
Hessian term (for the AP cut) is pure trace, by the form of our sweeps. -/
def aimed (σ : News) (T : Tilt) : Beam := fun p =>
  B.via σ T p - pack p.2 (ahess (B.decode (B.cast T p 0)) (n p.2))

/-- Calibration: with a particular (background) marked shear, zero AP
shear at all late times. -/
def Balanced (σ : News) (a : ℝ) : Prop :=
  ∀ p : Sky, a < p.1 → p.2 ≠ 0 → B.aimed σ straight p = 0

/-- Send a *change of shear* into the marked frame. -/
def ship (T : Tilt) (S : Beam) : News := fun p =>
  if sp p = 0 then 0 else
  let N := B.ray p
  let u := Classical.epsilon fun u => u ≠ 0 ∧ n u = N
  (B.R / B.ratio N ^ 3) •
    (B.jac N * unpack u (S (B.whenCut T p, u)) * (B.jac N)ᵀ)

/-- Additive news for a pulse of shear `S`. -/
def dispatch (T : Tilt) (S : Beam) : News := fun p =>
  (-2:ℝ) • deriv (fun t => B.ship T S (tx t (sp p))) (p 0)

end Bridge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri
