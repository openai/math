module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Frame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Mirror
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.MapTame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Broadcast

/-!
# Band estimates before general arity frame tameness

Restriction and reset band maps are strictly tame. Therefore,
if we already have tame frames at both ends, even the Wide system
maps are tame.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {C : Context} {I : Type} {u : I → ℝ} {X Y : I → Ribbon}
variable (hx : Ctrl C u X) (hy : Ctrl C u Y)
variable {v w : I → Place ℚ}

include hx hy

theorem band_restrict (h : ∀ i, Restrict (X i) (Y i))
    (mw : Moderate u (fun i => (w i).sizeR)) :
    Wide.Band.MapTame C.tame u (fun i => (res C (X i) (Y i)).localMap (w i)) := by
  exact Dial.Audible.restrict (Dial.audible C _) hx hy mw h

theorem band_reset (h : ∀ i, Reset (X i) (Y i) (v i))
    (mw : Moderate u (fun i => (w i).sizeR)) :
    Wide.Band.MapTame C.tame u (fun i => (res C (X i) (Y i)).localMap (w i)) := by
  exact Dial.Audible.reset (Dial.audible C _) hx hy mw h

variable (fx : Wide.Frame.Tame C.tame Place.sizeR u (fun i => (X i).frame C))
variable (fy : Wide.Frame.Tame C.tame Place.sizeR u (fun i => (Y i).frame C))

include fx fy

theorem restrict_given (h : ∀ i, Restrict (X i) (Y i)) :
    Wide.MapTame C.tame Place.sizeR u (fun i => res C (X i) (Y i)) :=
  .of_one fx fy (.one ..) (fun i => (h i).fits (hx.valid i) (hy.valid i))
    (v:=fun _ => .two) (.const ..) (hx.band_restrict hy h (.const ..))

theorem reset_given (h : ∀ i, Reset (X i) (Y i) (v i)) :
    Wide.MapTame C.tame Place.sizeR u (fun i => res C (X i) (Y i)) :=
  .of_one fx fy (.shift (hx.resetCost hy h).2.smallPole)
    (fun i => (h i).fits (hx.valid i) (hy.valid i))
    (v:=fun _ => .two) (.const ..) (hx.band_reset hy h (.const ..))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl
