module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Commission
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Fuse

/-!
# The sharply priced model

Export the dress with its properties.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
open P2 P4 BSD.Bound Log _root_.CategoryTheory CategoryTheory SharedCat

theorem exists_accurate : ∃ r : Register, r.Accurate := by
  exact Restore.delivered

namespace Bill

variable {α β I : Type} [Finite I] [LinearOrder I]
variable {C : Context} {P : Primary} {b : Budget α}
variable {B : α → AxBlock ℝ I} {x : I} {c : α → ℝ}
variable (u : Bill C P b B x c)

def dress : Dress (booth C.R b B) u.X :=
  exists_accurate.choose.dress u

private theorem keeps : exists_accurate.choose.Keeps u :=
  exists_accurate.choose_spec u

theorem pmat : IsPMat (blankRays b I) u.dress.Y :=
  (keeps u).pmat

theorem frame : IsFrame u.margin u.margin FrameRule (RΓ u.dress.Y) :=
  (keeps u).frame

theorem coat (q : β → α) :
    u.dress.Coat (haul C.R b B q) (u.pull q).dress (u.pullTxn q) :=
  (keeps u).coat q

theorem short (s : Cut (Ctrl b.loose.u ℝ)) (hs : Slate c s.val) :
    (u.dress.slot [iarch x s]).PaidHom (u.ink.slot [iarch x s]) (u.exit s) ∧
    (u.ink.slot [iarch x s]).PaidHom (u.dress.slot [iarch x s]) (u.enter s) :=
  (keeps u).short s hs

abbrev ward (d : OTb b.loose I) : Ward (booth C.R b B) (u.Wire d) := u.dress.ward d

theorem fan {y : I} {f : Fringe b.loose} {A N D} (w : f.Fan y A N D) (h : u.Wide A) :
    ((u.pull f.drop).ward N).Cover (u.ward D) (fringe_batch f) (u.row w) :=
  (keeps u).fan w h

end Bill

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall
