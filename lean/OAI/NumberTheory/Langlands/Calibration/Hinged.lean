module

public import OAI.NumberTheory.Langlands.Calibration.Hinge
public import OAI.NumberTheory.Langlands.Probe.WarpAPI
import OAI.NumberTheory.Langlands.Calibration.Hinge.JointBox
import OAI.NumberTheory.Langlands.Calibration.Hinge.JointSum
import OAI.NumberTheory.Langlands.Probe.CurryAPI

/-! # Hinge lemma: induction -/

namespace OAI.NumberTheory.Langlands.Calibration

open Probe

public theorem hingeAPI [WarpAPI] : HingeAPI where
  hinged {_} _ P {_} _ d := axes_induction (fun _ _ x => Hinged P x) (Hinge.empty P _)
    (by
      intro _ _ x a n
      obtain ⟨r,h⟩ := WarpAPI.warp ℤ (fun _ : Unit => n) x
      exact Hinge.sum r h (Hinge.unit P n) a)
    (fun r => Hinge.relabel r.symm)
    _ d

end OAI.NumberTheory.Langlands.Calibration
