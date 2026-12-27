module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Control
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonSize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Verdict
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Cascade.Beacon


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl

variable {I : Type} {u : I → ℝ} {C : Context} {r : I → Ribbon}

theorem frame_tame (h : Ctrl C u r) :
    Wide.Frame.Tame C.tame Place.sizeR u (fun i => (r i).frame C) := by
  exact Cascade.beacon (Cascade.lite C) h

theorem tame (h : Ctrl C u r) :
    Wide.Tame C.tame Place.sizeR u (fun i => (r i).wide C) :=
  h.frame_tame.obj

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl
