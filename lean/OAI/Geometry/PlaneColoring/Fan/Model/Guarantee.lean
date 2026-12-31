module

import OAI.Geometry.PlaneColoring.Fan.Model.Extension

public import OAI.Geometry.PlaneColoring.Fan.Model
public import OAI.Geometry.PlaneColoring.Fan.Schema

/-!
# Fan guarantee interface
-/

open OAI.Tactic

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Fan.Model

open FiniteModel

variable {H : Cover} [H.Good] {s : Stage}

/-- Fan completeness. -/
theorem extension (m : Model H s) :
    ∃ x : Sig s, x.toView = m.view ∧ Rules x :=
  m.extensionCore

def sig (m : Model H s) : Sig s :=
  { m.extension.choose with toView := m.view }

theorem rules (m : Model H s) : Rules m.sig := by
  let x := m.extension.choose
  exact Eq.mp (congrArg (fun v => Rules {x with toView := v}) m.extension.choose_spec.1)
    m.extension.choose_spec.2

end OAI.Geometry.PlaneColoring.Fan.Model
