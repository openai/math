module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.Pad.Sharp.DifferenceEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayoutElasticDrive
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Wall.KeyComponentsOfSolution

/-!
# Applying padding estimates to the wall returns

Paper II A12. We reduce the strip moment changes for a padding population
to expressions in its normalized velocity, density and load. On Spin
we also need to compare the load against the idealized elastic response.

Besides these properties, we will provide the input bounds for the
sharp padding estimates.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.SpinPadding
open Analysis.AsymptoticField Set Packet Wall
open ElasticDrive.Pad (Run)
open scoped FastPack

variable [Scale] [Challenge]

section
open ElasticDrive.Pad
variable [ElasticDrive.Base] [Paired]

def model (n : Duo Ypk) : Duo Qpkt :=
  fun w => (solveFull n w).load (n w)

/-- The thinner region next to the elastic singularity. -/
def rim := {x : ((𝓡 × 𝓡) × 𝓡) × 𝓡 | ‖1 - x.1.2‖ ≤ hrad (-0.008)}

class ModelTail [ElasticDrive.Reference] : Prop where
  mid : ∀ n ∈ ample, DO (model n) Mid (hrad (-0.1))
  far : ∀ n ∈ ample, DO (model n) Far (prad (-0.03))
  face : ∀ n ∈ ample, DO (model n) rim (hrad (-0.002))

end

class Applied where
  run : Block → Post → Duo Run
  area : Block → Post → Duo Qpkt

namespace Applied

variable [Applied]

def load (b : Block) (p : Post) : Duo Qpkt :=
  fun w => (run b p w).m * (run b p w).rr (area b p w)

variable [AxisymmetricTransport] [Vacuum] [Spool] [LayoutPkt]

def noise (b : Block) (p : Post) : Duo Qpkt :=
  fun w => area b p w - (p.scene w).Ybase b .pad

open Spool (returnMom)

/-- Estimates on the pad strip moments. -/
structure Return (b : Block) (p : Post) : Prop where
  noiseFits : Fits (noise b p) (Real.exp (-1e31))
  n : DO (fun w => (returnMom b .pad p w).n -
    intQ (popQ b .pad * (run b p w).m)) univ (prad (-0.5))
  j : DO (fun w => (returnMom b .pad p w).j -
    P • intQ (popQ b .pad * ((run b p w).m * (run b p w).u))) univ (prad (-0.5))
  g : DO (fun w => (returnMom b .pad p w).g +
    red (intQ (((P ^ 2) • popQ b .pad) * load b p w))) univ (prad (-0.5))

variable [SceneRule]

class ReturnLaw : Prop where
  spin : ∀ p ∈ Post.box .spin .pad, Return .spin p
  cap : ∀ p ∈ Post.box .cap .pad, Return .cap p

open ElasticDrive.Pad
variable [ElasticDrive.Base] [Paired]

def ideal (p : Post) :=
  model (spinRow (fun w => (p.scene w).engine.rows))

class CompareLaw : Prop where
  compare : ∀ p ∈ Post.box .spin .pad,
    DO (load .spin p - ideal p) univ (hrad (-0.002))

/-- Sharper input available in Cap. -/
structure CapEdge (Y : Duo Qpkt) (r : Duo Run) : Prop where
  v : Sharp.Bound (r .dry).v (hrad (-4))
  u : WOver ((r .dry).u - Q) tWeight Farᶜ (.const (hrad (-4)))
  m : WOver ((r .dry).m - 1) tWeight Farᶜ (.const (hrad (-4)))
  forces : Sharp.Forces Y r (hrad (-4))

/-- Dry spatial slopes of cap area perturbation are tiny. -/
def CapSlope (Z : Qpkt) : Prop :=
  Sharp.Bound (dz Z) (hrad (-2.03)) ∧ Sharp.Bound (da Z) (hrad (-2.03))

class InputLaw : Prop where
  spin : ∀ p ∈ Post.box .spin .pad, Sharp.Admissible (area .spin p) (run .spin p)
  cap : ∀ p ∈ Post.box .cap .pad, Sharp.Admissible (area .cap p) (run .cap p)
  sharper : ∀ p ∈ Post.box .cap .pad,
    CapSlope (area .cap p .dry - AxisymmetricTransport.Y .cap .pad) →
      CapEdge (area .cap p) (run .cap p)

end Applied
end HarmonicTransfer.SpinPadding

end

end OAI.MathematicalPhysics.NavierStokes
