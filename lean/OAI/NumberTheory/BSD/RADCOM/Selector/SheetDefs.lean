module
public import OAI.NumberTheory.BSD.RADCOM.Selector.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Hom

/-!
Selectors on an object of a sheet. Conventions analogous to Label.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Selector

open Sheet

variable {C : Sheet} {X Y : C.Ob} {α : Type*} (P : Selector X.End α)

/-- Cut associated to an event. -/
def cut (s : Set α) : C.Cut := (P s).arr.im

theorem im_event (s) : (P s).arr.im = P.cut s := rfl

theorem cut_le_full (s) : P.cut s ≤ X.full := by
  simpa only [cut, Ob.Hom.tgt_arr] using (P s).arr.im_le_full

/-- Cut stable by all selectors. -/
structure Stable (U : C.Cut) : Prop where
  le_full : U ≤ X.full
  map_le (s) : (P s).arr.map U ≤ U

/-- Arrow intertwines selectors. -/
structure Intertwines (Q : Selector Y.End α) (f : C.Arr) : Prop where
  on : f :ₒ X ⟶ Y
  comm (s) : f ⊚ (P s).arr = (Q s).arr ⊚ f

end OAI.NumberTheory.BSD.RADCOM.Selector
