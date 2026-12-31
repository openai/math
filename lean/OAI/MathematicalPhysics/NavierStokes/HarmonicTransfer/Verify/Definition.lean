module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EndpointDefinition

/-!
# Physical-coordinate verification API

Paper II §A16 (verification in physical coordinates), in the variant
for the single-layer emission theorem. Input: material layer with its two
irrotational regions; output: one regular Euler velocity on ordinary
(unrolled) space, in a compact-impulse gauge. Here all the space-time
variables are Colombeau, as are the fields and equations.

Labels are 3-dimensional; each of the seams has label set an **exact**
straight cylinder; far away along the cylinder is a taper. All-space claims
can be made with an arbitrarily large polynomial radius. `Stage` crops out
a finite cylinder; its core already contains all the impulse.

We include a preparation interval to enable the verification by following
material paths starting at an initialization time `t₀`. Before the final
stage we don't even require the Euler equations except at the taper and
near the seams.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Verify

open Filter Set Function
open Analysis.AsymptoticField Endpoint
open scoped FastCol Topology

section
variable [Scale]

/-- Cylinder of labels with radial range `J`, truncated at radius `R`. -/
def cyl (R : ℝ) (J : Set 𝓡) : Set AsymptoticVector3 :=
  region R ∩ rad ⁻¹' J

def layer (R : ℝ) := cyl R (Icc 0 1)
def faces (R : ℝ) := cyl R {0, 1}

/-- Verification input data (see `Valid` below for conditions). -/
structure Trial where
  /-- Background velocity in this frame -/
  U : AsymptoticVector3
  /-- Particles (in physical coordinates, in the observation frame) -/
  Y : 𝓡 → AsymptoticVector3 → AsymptoticVector3
  /-- Physical pressure evaluated on particles -/
  p : 𝓡 → AsymptoticVector3 → 𝓡
  /-- Initial layer gauge in material coordinates -/
  ψ : AsymptoticVector3 → 𝓡
  /-- Vacuum velocity potential in physical coordinates (both vacua) -/
  φ : 𝓡 → AsymptoticVector3 → 𝓡
  start : 𝓡
  finish : 𝓡
  /-- Initialization time -/
  t₀ : 𝓡
  /-- Extension width in the radial coordinate -/
  δ : 𝓡
  /-- Finite cylinder length for eventual output to `Stage` -/
  X : 𝓡
  /-- Radial buffer of the material core, per `Stage` -/
  ε : 𝓡

namespace Trial
variable (d : Trial)

/-- Particle velocity. -/
def V (t : 𝓡) (a : AsymptoticVector3) := dirDerivWithin univ 1 (d.Y · a) t

/-- Vacuum velocity (both interior and exterior). -/
def v (t : 𝓡) (x : AsymptoticVector3) := d.U + cgrad univ (d.φ t) x

def slab (R : ℝ) := cyl R (Ioo (-d.δ) (1 + d.δ))

/-- Locations where the vacuum equations are required (includes the faces). -/
def vacuum (R : ℝ) (t : 𝓡) := region R \ (d.Y t '' cyl R (Ioo 0 1))

def I := Ioo d.start d.finish
def active := d.I ∩ Ici d.t₀
end Trial

/-- Hypotheses on the trial fields. All caps are positional. The material chart
`Y` is also supplied on slightly extended slabs to simplify differentiation. -/
structure Valid (T : 𝓡) (C R : ℝ) (d : Trial) : Prop where
  start : d.t₀ ∈ d.I
  final : times T ⊆ d.active
  span : ∀ t ∈ d.I, ‖t - d.t₀‖ ≤ Real.exp C
  width : 0 < d.δ
  length : d.X ∈ Icc 1 (cpowN C)
  buffer : d.ε ∈ Icc (cpowN (-C)) (1 / 4)
  norm_U : ‖d.U‖ ≤ Real.exp C
  chart : Cap C (d.I ×ˢ d.slab R) (fun z => d.Y z.1 z.2 - z.2)
  pressure : Cap C (d.I ×ˢ d.slab R) (uncurry d.p)
  initial : Cap C (d.slab R) d.ψ
  injective : ∀ t ∈ d.I, InjOn (d.Y t) (d.slab R)
  jac : ∀ t ∈ d.I, ∀ a ∈ d.slab R,
    Real.exp (-C) ≤ ‖(jacobianWithin univ (d.Y t) a).det‖
  outside : ∀ t ∈ times T, ∀ a ∈ layer R, 1 / 2 ≤ dotProduct (d.Y t a) (d.Y t a)
  volume : ∀ t ∈ times T, ∀ s ∈ times T, ∀ a ∈ layer R,
    (jacobianWithin univ (d.Y t) a).det = (jacobianWithin univ (d.Y s) a).det
  momentum : ∀ t ∈ d.active, ∀ a ∈ layer R,
    (t ∈ times T ∨ a ∉ core d.X d.ε) → ∀ h,
    dotProduct (dirDerivWithin univ 1 (d.V · a) t)
      (dirDerivWithin univ h (d.Y t) a) = -dirDerivWithin univ h (d.p t) a
  launch : ∀ a ∈ layer R, a ∉ core d.X d.ε → ∀ h,
    dirDerivWithin univ h d.ψ a = dotProduct (d.V d.t₀ a - d.U) (dirDerivWithin univ h (d.Y d.t₀) a)
  trace : ∀ a ∈ faces R, d.ψ a = d.φ d.t₀ (d.Y d.t₀ a)
  vacReg : ∃ S, IsOpen S ∧ RegularOn (uncurry d.φ) S ∧
    ∀ t ∈ d.active, ∀ x ∈ d.vacuum R t, (t, x) ∈ S
  vacJet : ∀ t ∈ d.active, ∀ x ∈ d.vacuum R t,
    JetBound {v | ‖v‖ ≤ Real.exp (-C)} (uncurry d.φ) (t, x) (Real.exp C)
  harmonic : ∀ t ∈ times T, ∀ x ∈ d.vacuum R t, clap univ (d.φ t) x = 0
  kinematic : ∀ t ∈ d.active, ∀ a ∈ faces R,
    ∃ h, dirDerivWithin univ h rad a = 0 ∧
      d.V t a - d.v t (d.Y t a) = dirDerivWithin univ h (d.Y t) a
  dynamic : ∀ t ∈ d.active, ∀ a ∈ faces R,
    let x := d.Y t a
    d.p t a + dotProduct (d.v t x) (d.v t x) / 2 + dirDerivWithin univ 1 (d.φ · x) t = 0

end

end HarmonicTransfer.Verify

end

end OAI.MathematicalPhysics.NavierStokes
