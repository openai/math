module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.PrimitivesAPI
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairModel

/-!
# Symbols on the packed background

The variable `z : PS 3` consists of position x and coordinate spatial
covector. Matrix-valued symbols below have reflected the latter to
auxiliary-frame coordinates as needed via `ξ`; scalar geometric
quantities are computed in coordinates.

In particular we prescribe a covariance symbol `q` in terms of
the distribution function and the state of a pure wave.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.CEFE.Wave SmoothBranching.Micro SmoothBranching.Stat.Rf Reduction
variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y)

def eval {E : Type} (g : Mat 4 4 → V 3 → E) (t : ℝ) (z : PS 3) :=
  g (a.m (tx t z.1)) (a.ξ z.1 z.2)

/-- Time-independent weight symbol. -/
def length (z : PS 3) := eucl (a.ξ z.1 z.2)

def phase (σ : Bool) (t : ℝ) (z : PS 3) :=
  Stat.Rf.F.phi (a.e (tx t z.1)) σ z.2

def flux (σ : Bool) (t : ℝ) (z : PS 3) : V 4 :=
  let m := a.e (tx t z.1)
  m.det • Stat.Rf.F.raised m σ z.2

def lift (σ : Bool) := a.eval (fun m => sing m σ)

def listen (σ : Bool) := a.eval (fun m => Reduction.listen m σ)

def ticket (N : ℝ) (σ : Bool) (t : ℝ) (z : PS 3) : ℝ :=
  let s := phaseSign σ / N
  (-s * (2 * Real.pi)^3 * a.f (tx t z.1) (s • z.2)) / a.flux σ t z 0

def price (σ : Bool) (t : ℝ) (z : PS 3) : ℝ :=
  (-phaseSign σ * (2 * Real.pi)^3 * a.f (tx t z.1) (phaseSign σ • z.2)) / a.flux σ t z 0

section

variable {J : Type} (T : Bool → ℝ → MSym 3 (Idx Pol) J)

/-- One branch of the covariance power for waves with transfer matrices
`T` from polarization to output slots. -/
def shade (σ : Bool) (t : ℝ) (z : PS 3) : Matrix J J ℂ :=
  a.price σ t z • (T σ t z * (T σ t z)ᴴ)

def scaledPower (N : ℝ) : Spectrum J :=
  fun σ t z => a.shade T σ t (z.1, N⁻¹ • z.2)

end

/-- State spectrum in the actual frequencies. -/
def q (N : ℝ) : Spectrum I :=
  a.scaledPower a.lift N

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary
