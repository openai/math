module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.PressureEstimateForMarkedLaw
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Loom.Commission

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LocalProgram
open Analysis.AsymptoticField Set
open scoped FastCol
open PressureLaw

/-!
## Patches of a pressure film
-/

variable [Scale]
open scoped Matrix Matrix.Norms.Elementwise Quick

/-- Local script on a single island of hats. -/
structure Booth (α σ : Type) where
  /-- Includes any weight. -/
  sensor : α → FieldOn AsymptoticMatrix3
  actor : α → FieldOn AsymptoticMatrix3
  pin : α → σ → AsymptoticVector3 → 𝓡

/-- Branch stress for a marked script, given a signal and a read
field (deformation tilt). `law` will ask for exactly this contribution
where the mark is nonzero. -/
def Booth.wave {α σ : Type} [Index σ] (p : Booth α σ) (a b : 𝓡)
    (signal : σ → 𝓡) (j : α) (x : AsymptoticVector3) (μ : 𝓡)
      (M : FieldOn AsymptoticMatrix3) (t : 𝓡) : AsymptoticMatrix3 :=
  let reading := intervalIntegral a b (fun s => contract (p.sensor j (s, x)) (M (s, x)))
  let writing := total fun k => p.pin j k x * signal k
  (μ * (reading + writing)) • p.actor j (t, x)

variable [Params]

/-- Branch marking in a shared stripe schedule.
The local scripts on port islands give patchwise pressure contributions. -/
structure Poster (α σ : Type) where
  booth : Station → Booth α σ
  /-- Lane marker (applied to vertical coordinate). -/
  mark : α → 𝓡 → 𝓡

open ShearAmplifier.Loom (roads warp)

open Relay (StressLaw)
open Cadence BufferedCylinder Material

variable [LaunchLabels.Address] [BufferedCylinder.Day] [Act] [Farm]

-- `Station` here = `ShearAmplifier.Sharp.Port`; `lot i` = `ShearAmplifier.Sharp.U i`.
abbrev port (i : Station) := FinalInsertion.Station.port i

abbrev lot (i : Station) := (port i).U

namespace Poster

variable {α σ : Type} (P : Poster α σ)

/-- The stress assignment: input/history read through time, plus
the signal term. Within the specified domain: blank off the stripes or off lots. -/
def law [Index σ] (a : 𝓡) (signal : σ → 𝓡) : StressLaw :=
  fun M S =>
    (∀ i x, x ∈ lot i → ∀ t ∈ Icc a finish,
      ∀ j, P.mark j (x 2) ≠ 0 →
        S (t, x) = (P.booth i).wave a finish signal j x (P.mark j (x 2)) M t) ∧
    (∀ x ∈ yard 7.6, ∀ t ∈ Icc a finish, S (t, x) ≠ 0 →
      ∃ i j, x ∈ lot i ∧ P.mark j (x 2) ≠ 0)

variable [Index α] [Index σ]

/-- Marks billed on the `warp` width; marks minus one have small primitive. -/
structure Marked : Prop where
  size : ‖Index.size α‖ ≤ cost 802
  bill : Bill (Box.jet univ warp) P.mark (cost 802)
  apart (j k z) : P.mark j z ≠ 0 → P.mark k z ≠ 0 → j = k
  primitive (j) : ∃ f : 𝓡 → 𝓡, Regular f ∧
    (∀ z, ‖f z‖ ≤ (cost 803.8)⁻¹) ∧
    ∀ z, dirDerivWithin univ 1 f z = P.mark j z - 1

end Poster

abbrev cut (U : Set 𝓡) (t₀ : 𝓡) (i : Station) : Box Event :=
  (Drum.space (Icc t₀ finish) roads ∅ 0).box ⟨U, lot i⟩

/-- Pose over a single patch. We require interior support only on the
actor. Supports assembly: can taper the local sensor, keeping it
intact at labels where the actor ever fires. -/
structure Booth.OK {α σ : Type} [Index α] [Index σ] [FinalInsertion.Collars]
    (P : Booth α σ) (U : Set 𝓡) (a t₀ : 𝓡) (i : Station) : Prop where
  sensor : Bill (cut U t₀ i) P.sensor (cost 802)
  actor : Bill (cut U t₀ i) P.actor (cost 802)
  pin : Bill (Box.jet (lot i) roads) (Function.uncurry P.pin) (cost 802)

  early (j) : ∀ t ∈ Icc a finish, ∀ x ∈ lot i, ‖P.sensor j (t, x)‖ ≤ cost 812.5
  holds (j) : ∀ t ∈ U, ∀ x ∈ lot i, P.actor j (t, x) ≠ 0 →
    0.001 ≤ (port i).collar x
  order (j) : ∀ t ∈ Icc a finish, ∀ x ∈ lot i, P.actor j (t, x) ≠ 0 →
    hand (-1) < t ∧ ∀ s ∈ Icc a finish, P.sensor j (s, x) ≠ 0 → s < t

end PressureFeedback.LocalProgram

end

end OAI.MathematicalPhysics.NavierStokes
