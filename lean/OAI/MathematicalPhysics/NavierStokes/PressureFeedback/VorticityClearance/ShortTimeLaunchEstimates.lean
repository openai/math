module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Ticket
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.RightInverseStations
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Receipt

/-!
# Short-solve launch currency

`Seal` specifies support and width for an actual scalar launch (after taking
a section). The launch is through the larger disk, not just on the annular
yard. Its horizontal curl (as an axial impulse) is supported in the yard.

`LaunchBounds` handles such launches through the phase offsets, including aperture rates
on the yard.

The `Motif` cuts the launch down to this currency, in the B lane. See
`Linger`: its primitive keeps the cost low.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance

open Analysis.AsymptoticField MovingDomain NonlinearStack WindingPlacement Set Cadence
open BufferedCylinder
open scoped FastCol

open Metric

variable [Scale]

/-- Waveform of mean one. -/
structure Layer.Loop (f : 𝓡 → 𝓡) : Prop where
  periodic : Function.Periodic f 1
  reg : Regular f
  jet : ∀ z, JetBound (closedBall 0 1) f z 1
  mean : intervalIntegral 0 1 f = 1

/-- Short periodic bursts, inside the B lane. -/
class Motif where
  χ : 𝓡 → 𝓡
  loop : Layer.Loop χ
  inside : Function.support χ ⊆ fan none 0.1

variable [Params]

/-- Horizontal launch rate at sections (after pitch evaluation). -/
abbrev waxX := rate 485
abbrev waxZ := rate 800 * rate 490
abbrev waxCash := rate 490

def waxDirs : Set AsymptoticVector3 := window waxX⁻¹ waxZ⁻¹

variable [Day] [Act] [LaunchLabels.Address]

def lantern : Set AsymptoticVector3 := {x | phase (x 2) ∈ fan none 0.1}

/-- Clearance cutoff after phasing. -/
def rhythm [Motif] (x : AsymptoticVector3) := Motif.χ (phase (x 2))

omit [Params] in
lemma norm_rhythm [Motif] (x) : ‖rhythm x‖ ≤ 1 := (Motif.loop.jet _).norm

variable [ReferenceMotion.Plate] [Material.Farm]

def waxCore := PortEnvironment.shelf ∩ lantern
def sparkCore := yard 6.28 ∩ lantern

/-- After taking a section. -/
structure Seal (p : AsymptoticVector3 → 𝓡) (A : ℝ := waxCash) : Prop where
  reg : Regular p
  jet (x) : JetBound waxDirs p x A
  inside : Function.support p ⊆ waxCore
  curl : Function.support (ccurl univ (StressInverse.vertical p)) ⊆ sparkCore

variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}

/-- Short-solve launch currency. -/
structure LaunchBounds (b : Banner I J) (p : Field I 𝓡) : Prop where
  «seal» (σ) : Seal (p σ)
  good : Good b (yard 8) waxZ p

namespace Seal

variable {A B : ℝ} {f : AsymptoticVector3 → 𝓡}

lemma mono (a : Seal f A) (le : A ≤ B) : Seal f B :=
  { a with jet := fun x => (a.jet x).mono le }

lemma smul (a : Seal f A) (z : 𝓡) : Seal (z • f) (‖z‖ * A) := by
  have r : Regular (z • f) := (RegularOn.const _).smul a.reg
  refine ⟨r, fun x => (JetBound.const _).smul (a.jet x),
    (Function.support_const_smul_subset ..).trans a.inside, ?_⟩
  have v : StressInverse.vertical (z • f) = fun x => z • StressInverse.vertical f x :=
    funext fun x => mul_smul _ _ _
  have c : ccurl univ (StressInverse.vertical (z • f)) =
    z • ccurl univ (StressInverse.vertical f) := by
    rw [v]
    exact funext (ccurl_smul_post _ _)
  rw [c]
  exact (Function.support_const_smul_subset ..).trans a.curl

end Seal
end PressureFeedback.VorticityClearance

end

end OAI.MathematicalPhysics.NavierStokes
