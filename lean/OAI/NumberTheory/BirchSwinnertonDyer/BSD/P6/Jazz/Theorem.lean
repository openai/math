module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Arrangement
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Concert

/-!
# Tying a chord: criterion applied to an epoch
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz

open P4.Snake Gear

/-- Given geometric factors on the grid with transition identities,
strict delays,
and motion compatibility (all only required at individual faces and
negative vertices), conclude all Tie equations in ordinary depth,
including the diagonal snake identity after vacuum-extension comparisons. -/
public theorem ties {e : Epoch} {T : Theme} {q : ℝ → ℝ} {h : e.Zone T.all}
    (d : Chord.Deck e T h q) (N : Bass (e.region T.A) T)
    (f : (arrangement d N).track.factors)
    (turns : (arrangement d N).track.Turns f)
    (stays : ∀ r, (arrangement d N).Stays f r)
    (cozy : (arrangement d N).Cozy f)
    (responsive : Responsive d N f) :
    ∃ a : d.Lacing, d.Plays a ∧ d.Resonant a := by
  exact performed d N f turns stays cozy responsive

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz
