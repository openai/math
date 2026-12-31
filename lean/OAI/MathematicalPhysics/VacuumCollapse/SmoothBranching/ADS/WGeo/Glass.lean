module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lab.WBaseDetuneBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoRaysBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# The cuts and the sensor

Definitions, for the station construction over K. See ADS projective
return observation. Positive time is futureward. All these cones are
built from regular fillings (also in the screened problem).

A `Glass` stores two graphs in disk coordinates, outgoing (`plus`,
future) and ingoing (`minus`, past). Vertex at `vertex`, near t = 0.
`cut` for the past graph has π added to it, for comparing at the
wall. The graphs are for the **stamped** metric with phase at time zero
given by the argument θ. In particular the vertex and cuts are
independent of that phase.

`glass` is the remarkable pair with both graphs eikonal and with
the future cut having mean π/2, and the sensor is given by the
difference of cuts. Use under ordinary echo conditions at primary
q(0) = 0. For launching we will also splice to fixed cuts, making a
slight eikonal error.

Throughout, use the actual speed (not the speed before scaling by
the energy parameter).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab
open Echo.Rays (Dir)
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

structure Glass where
  vertex : K
  cut : Dir → KS2 → K
  face : Dir → Phase → K → KS2 → K

namespace Glass

instance : Inhabited Glass := ⟨⟨0, 0, 0⟩⟩

def band : Set K := Set.Icc 0 (K.pi / 2)

def radius (χ : K) : K := K.sin χ / (1 + K.cos χ)

/-- Conormal in disk coordinates, normalized to have negative unit
time component. Use away from χ = 0. -/
def conormal (A : K → KS2 → K) (χ : K) (n : KS2) : KV 4 :=
  let r := radius χ
  let u := difZ (fun y => A y n) χ (1 : K)
  ktx (-1) (((1 + K.cos χ) * u) • n.val + r⁻¹ • KS2.grad (A χ) n)

/-- Null test for a single graph, on a single stamp. Again used
away from χ = 0. -/
def defect (g : KV 4 → KMat 4 4) (A : K → KS2 → K) (χ : K) (n : KS2) : K :=
  let p := ktx (A χ n) (radius χ • n.val)
  let ξ := conormal A χ n
  ξ ⬝ᵥ ((g p)⁻¹ *ᵥ ξ)

/-- Eikonal residuals for a pair of graphs. -/
def residual (G : Glass) (ν : Phase) (g : LabTen)
    (σ : Dir) (θ : Phase) : K → KS2 → K :=
  defect (stamp ν g θ) (G.face σ θ)

/-- Close to the empty cones, and regular. We will use more
refined widths in echo arguments. -/
structure Close (G : Glass) : Prop where
  start (σ θ n) : G.face σ θ 0 n = G.vertex
  plus (θ n) : G.face .plus θ (K.pi / 2) n = G.cut .plus n
  minus (θ n) : G.face .minus θ (K.pi / 2) n = G.cut .minus n - K.pi
  regular (σ θ) : RegularZ (c 159)
    (Function.uncurry (G.face σ θ)) (band ×ˢ Set.univ)
  price (σ θ χ n) : χ ∈ band →
    Price ((s 600 : ℝ)/2 - c 155) (G.face σ θ χ n - σ.val * χ)

/-- Normalized pair of cones. -/
structure Adjusted (G : Glass) (ν : Phase) (g : LabTen) : Prop extends G.Close where
  eikonal (σ θ χ n) : χ ∈ band → χ ≠ 0 → G.residual ν g σ θ χ n = 0
  mean : integralZ kProb2 (G.cut .plus) = K.pi / 2

end Glass

/-- The normalized cones, when they exist. -/
def glass (ν : Phase) (g : LabTen) : Glass :=
  Classical.epsilon fun G : Glass => G.Adjusted ν g

/-- Sensor (delay is positive). -/
def sensor (ν : Phase) (g : LabTen) (n : KS2) : K :=
  ((glass ν g).cut .plus n - (glass ν g).cut .minus n) / mon (s 600)

/-- Adjust both graphs of G to the cut t, by adding a taper times
the cut discrepancy on each side. -/
def splice (G : Glass) (t : KS2 → K) : Glass where
  vertex := G.vertex
  cut _ := t
  face σ θ χ n :=
    G.face σ θ χ n + K.smoothTransition (5 * (χ - 1)) * (t n - G.cut σ n)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
