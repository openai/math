module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Calendar
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tale
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Deep.DeepFilm

/-!
# More on the layer

Interface for clients looking inside the launch timeline.

* Early/late pieces, depth effects (`Pieces`).
* `Early`: vorticity still tiny even through first pair of ramps.
* `Payout`: those ramps really paid, through the whole trip schedule.

Some stronger estimates in use in Paper III are retrieved using the
exact record of the launch (`Session.Archive` in Assembly).
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder

open Analysis.AsymptoticField HyperfiniteJoining Day Set
open Program (Percent)

namespace Session

wvariable AppointmentOK

/-- On the early piece the command is that of the pure winding track. -/
lemma cmd_front {t} (ht : Fringe schedWidth t park) :
    command t = dayTrack.whole.prog t := by
  unfold command
  rw [AppointmentOK.cmd, (AppointmentOK.early ht).cmd]
  rfl

lemma gamma_front [Percent] {t} (ht : Fringe schedWidth t park) : gamma t = 1 := by
  rw [gamma, AppointmentOK.dip_front ht, zero_mul, sub_zero]

end Session

variable [Scale] [p : Params] [Day] [Tale] [Signal] [Tip.Rigging]

class Pieces [Percent] : Prop where
  late {s} : Tip.Season.Valid s →
    Ambient (stage park tEnd) command gamma HyperfiniteJoining.budget (pe (-1000)) 1 (Tale.layer s)
  /-- Depth-dependent estimates on launch to park. -/
  whole {s} : Tip.Season.Valid s → Deep.Whole (Tale.layer s) command

variable [Appointment]

/-- Workspace control with smaller cost on a short leg. -/
abbrev Brief (L : Vortex) (a b : 𝓡) :=
  Room (L.current command) command (Icc a b) workspace 1 (Real.exp (p.S 211))

class Early : Prop where
  omega {s} : Tip.Season.Valid s → ∀ t ∈ Icc launch cut, ∀ x,
    ‖((Tale.layer s).base t).ω x‖ ≤ dn (-1e-22)
  last {s} : Tip.Season.Valid s → Brief (Tale.layer s) park cut

local notation "I" => Icc park tEnd

/-- Extra reading along parcels.
The credit estimate in a form for using this unwinding as part of a
longer program. The weight, velocity and length hypotheses are
local to `[park,tEnd]`, date of the first excursion through end of
unwinding. By support of the dip that is all we need. -/
class Payout : Prop where
  /-- Positive work (and a reserve after the first excursion)
  from the integrated length of a loaded string. -/
  earn {s} (hs : Tip.Season.Valid s)
      (y : 𝓡 → AsymptoticVector3) (L : 𝓡 → 𝓡)
      (hy : CTraj ((Tale.layer s).current command) y I)
      (live : ∀ t ∈ I, ((Tale.layer s).base t).a (y t) ≠ 0)
      (hL : ∀ t ∈ I, L t = clen (((Tale.layer s).base t).W (y t)))
      {u} (hu : u ≤ park) (t : 𝓡) :
      let profit := intervalIntegral u t (fun x => dirDerivWithin univ 1 Signal.dip x * L x)
      0 ≤ profit ∧ (paid ≤ t → dscale (-1000) ≤ profit)

export Payout (earn)

end HarmonicTransfer.BufferedCylinder

end

end OAI.MathematicalPhysics.NavierStokes
