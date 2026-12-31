module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.GeoTorBasic

/-!
# Optical normal form: angular formulas

Some names used for conjugated dynamics, in particular coordinates
exhibiting the two commuting rotations.

The target Hamiltonian of the conjugacy, in polar positions and
conjugate momenta, has the form
`I f(t,c) + Q`, where `Q` is quadratic at the foot (`r = 3, pr = 0`).
On the foot its vector field is a sum of rotations: geodesic flow on
the round sphere, and longitude rotation. We give angular coordinates
`u,v,L` for this: round sphere flow is linear rotation on the u,v
disk, coupled with translation of L, and longitude rotation acts by
translation of L only.

Other names here:
* `TS.castTo` (mixed → target map of a conjugacy)
* `Booth.Wide`, wider than `Booth.Shore`
* `Booth.arrow`, vector of the differential operator in linearization of
  the conjugacy equation
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped FastInstances

variable {α : Type}

namespace TS

/-- Assemble a `TS` from components. -/
def of (t phi r y pphi pr py : α) : TS α :=
  (t, vec3 phi r y, vec3 pphi pr py)

/-- Coordinate vector for compact time. -/
def tick [Field α] : TS α := (1, 0, 0)

/-- Coordinate vector for longitude. -/
def Z [Field α] : TS α := of 0 1 0 0 0 0 0

variable [Zoom]

/-- Angular sector used for round-sphere dynamics. `pφ` negative,
latitude in regular range, inclination `c` positive. Also assume `pφ`
unit-size and `c` not too small, in price sense. -/
structure Crown (z : TS K) : Prop where
  lat : |z.2.1 2| < K.pi/2
  west : z.2.2 0 < 0
  unit : ExactPrice 0 (z.2.2 0)
  c_low : Low 0 z.c

def u (z : TS K) : K :=
  K.sin (z.2.1 2)

def v (z : TS K) : K :=
  K.cos (z.2.1 2) * z.2.2 2 / z.I

def twist (c u v : K) : K :=
  K.arctan (u * v / (1+c-u^2))

def L (z : TS K) : K :=
  z.2.1 0 - twist z.c z.u z.v

/-- Reconstruct from angular coordinates (and t, pφ, radial variables). -/
def dial (t L u v pphi r pr : K) : TS K :=
  let c := K.sqrt (1-u^2-v^2)
  let cy := K.sqrt (1-u^2)
  of t (L + twist c u v) r (K.arctan (u/cy)) pphi pr (-pphi * v / (c * cy))

/-- Advance by round-sphere flow for j, and longitude rotation by k. -/
def rotor (z : TS K) (j k : K) : TS K :=
  dial z.1 (z.L - j + k)
    (z.u * K.cos j + z.v * K.sin j) (z.v * K.cos j - z.u * K.sin j)
    (z.2.2 0) (z.2.1 1) (z.2.2 1)

/-- Hamiltonian vector field (on spatial phase space at fixed time). -/
def ham (H : TS K → K) (z : TS K) : TS K :=
  let h := gradTS H z
  (0, h.2.2, -h.2.1)

/-- Round-sphere flow (`X_I`). -/
def U (z : TS K) : TS K := ham I z

/-- The map ξ, casting mixed to target coordinates. -/
def castTo (A : TS K → K) (z : TS K) : TS K :=
  (z.1, z.2.1 + (gradTS A z).2.2, z.2.2)

end TS

variable [Zoom]

namespace Booth

variable (b : Booth K)

/-- Orbital frequency in longitude, in addition to the round-sphere
flow (which also affects longitude). -/
def yawRate (tc : K × K) : K :=
  -difZ b.freq tc (0, 1)

/-- Angular (round-sphere flow) frequency. -/
def roundRate (tc : K × K) : K :=
  b.freq tc + tc.2 * b.yawRate tc

/-- The flow field of the target Hamiltonian, omitting Q.
It does not move (r,pr), and agrees with the full flow field
on the foot. Includes time. -/
def orbit (z : TS K) : TS K :=
  TS.tick + b.roundRate (z.1,z.c) • z.U + b.yawRate (z.1,z.c) • TS.Z

/-- Leading term in the generator A. -/
def initialA (z : TS K) : K :=
  (b.boost (z.2.1 2) - b.scale * z.c) * z.2.2 1

/-- Radially widened band (like `Shore` but different radius range).
We won't solve for conjugacy on all of this band, but having
good bounds on variables like the generator through this band
is useful. -/
def Wide (e : K) : Set (TS K) :=
  {z | -z.2.2 0 ∈ Set.Icc (0.2 + 0.01 * e) (2.5 - 0.01 * e) ∧
    |z.2.1 2| ≤ 1.542 - 0.0001 * e ∧
    0.0575 + 0.0001 * e ≤ z.c ∧
    |z.2.1 1 - 3| ≤ (3 - 0.01 * e) * b.scale ∧
    |z.2.2 1| ≤ (0.006 - 0.0001 * e) * b.scale * z.I}

/-- Polar transform of the metric (ignoring scale). -/
def sky (g : KV 4 → KMat 4 4) (x : KV 4) : KMat 4 4 :=
  let D := AxK.polarJac x
  Matrix.transpose D * g (b.m • AxK.polar x) * D

/-- Polar-input version of `klAlg`. The metric argument is now
already in polar coordinates. -/
def pkAlg (G : KMat 4 4) (Q : TS K → K) (z dA : TS K) : K :=
  OpticK.root G (z.2.2 + dA.2.1) + dA.1 -
    b.target Q (z.1, z.2.1 + dA.2.2, z.2.2)

/-- Polar-input version of `kl`. -/
def pkl (G : KV 4 → KMat 4 4) (A Q : TS K → K) (z : TS K) : K :=
  b.pkAlg (G z.loc) Q z (gradTS A z)

/-- Vector of linearization in the generator (polar metric input). -/
def pArrow (G : KV 4 → KMat 4 4) (A Q : TS K → K) (z : TS K) : TS K :=
  gradTS (b.pkAlg (G z.loc) Q z) (gradTS A z)

/-- In the linearization of KL with respect to the generator,
variation goes to its derivative along this vector. -/
def arrow (g : KV 4 → KMat 4 4) (A Q : TS K → K) (z : TS K) : TS K :=
  gradTS (b.klAlg (g (b.seat z)) Q z) (gradTS A z)

theorem kl_def (g : KV 4 → KMat 4 4) (A Q : TS K → K) :
    b.kl g A Q = b.pkl (b.sky g) A Q := rfl

theorem arrow_def (g : KV 4 → KMat 4 4) (A Q : TS K → K) :
    b.arrow g A Q = b.pArrow (b.sky g) A Q := rfl

end Booth

namespace Tor

/-- Schwarzschild photon frequency. -/
def nu : K := 1 / K.sqrt 27

/-- Normal quadratic in the Schwarzschild model. -/
def initialQ (z : TS K) : K :=
  nu * (3 * (z.2.2 1)^2 / (2 * z.I) - z.I * (z.2.1 1 - 3)^2 / 6)

end Tor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
