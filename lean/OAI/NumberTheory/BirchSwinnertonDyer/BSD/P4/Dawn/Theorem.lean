module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Calibration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Stairs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Dawn.Casting

/-!
# Chain maneuver on lyrics calibrated at the internal setting

Factorization through negative terms up to homotopy; with
obstruction-stage criteria for strict coefficients. This takes the
primitive cells at their internal twists (no pin reset necessary).
Assumptions include exteriority on primitive cells and identification
of their cohomology coefficients with the supplied lyrics.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open BSD.P4.Snake


namespace BSD.P4.Dawn

variable {T : Theme} {o : Pit} {p : ℤ}

/-- The two sets of stage conditions. -/
def Show.Stairs (D : Show T o) : Prop :=
  (∃ a, D.co.Stairs a) ∧ (∃ b, D.ev.Stairs b)

variable {x : Lyrics T o.key p} {D : Show T o} {e : D.Exposure}

/-- Dawn chain maneuver from calibration at internal twists. -/
theorem Calibration.first (c : Calibration e x (Tuning.low T p))
    (clear : e.Clear) (sound : D.Sound) :
    ∃ f, x.Turns f ∧ (D.Stairs → c.credits.Strict f) := by
  exact First.first c clear sound

end BSD.P4.Dawn

end OAI.NumberTheory.BirchSwinnertonDyer
