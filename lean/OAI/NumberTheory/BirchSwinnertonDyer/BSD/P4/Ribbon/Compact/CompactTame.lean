module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonLocal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RibbonSize
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Small

/-!
# Strict tameness, bounded arity

The bounded axes-card step, after band gauge matching in windows.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Compact

variable {I : Type} {u : I → ℝ} {C : Context} {X : I → Ribbon}

theorem frame_tame (k : Compact C X) (h : Ctrl C u X) :
    Wide.Frame.Tame C.tame Place.sizeR u (fun i => (X i).frame C) := by
  exact k.pass_frame h

theorem tame (k : Compact C X) (h : Ctrl C u X) :
    Wide.Tame C.tame Place.sizeR u (fun i => (X i).wide C) :=
  (k.frame_tame h).obj

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Compact
