module

public import OAI.NumberTheory.BSD.C10.DSL.Formula
public import OAI.NumberTheory.BSD.C08.Slot.Core
import OAI.NumberTheory.BSD.C08.Slot.Action
import OAI.NumberTheory.BSD.C08.Slot.Pair

/-!
# Growing a formula along a limiting slot

This is the analogue of `Formula.mapLim` for cylinders.
No assumptions on the engine besides slot core laws at the limit.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Slot

open Obj

variable {C : Stage} [C.Tensor] [Core C] [C.Strict] [C.TensorVol]
variable {X Y S Z : C.Obj}

theorem cut_id_tens_left (S : C.Obj) (U : (X ⊗ₒ Y).Cut) :
    ((id X).tens (left Y S)).cut U = U.incR S := by
  have h : (id X).tens (left Y S) = (iso (X.assoc Y S)).comp (left _ _) := by
    apply ext_lr <;> simp
  rw [h, comp_cut, iso_cut, left_cut]
  rfl

theorem map_incR (e : Y ⊗ₒ S ≅ₒ Z) (U : (X ⊗ₒ Y).Cut) :
    (X.id ⊗ₕ e.hom).map (U.incR S) = ((id X).tens (of e)).cut U := by
  have h : (id X).tens (of e) =
      (iso ((Iso.refl X).tens e)).comp ((id X).tens (left Y S)) := by
    rw [iso_tens, ← tens_comp, iso_comp_left, iso_refl, comp_id]
  rw [h, comp_cut, iso_cut, cut_id_tens_left]
  rfl

end OAI.NumberTheory.ShaFiniteness.Stage.Slot

namespace OAI.NumberTheory.BSD.C10.Formula

open ShaFiniteness Stage Transport

variable {e : Engine} {c d : Cfg} {E F : e.P.External}

/-- Cylinder by a slot on limiting spectator objects. -/
def growLim (p : Slot E.lim F.lim) (t : Formula e c E) : Formula e c F :=
  (t.cyl (.ofLim e.ultra p.aux)).mapLim p.fac.hom

theorem tr_growLim (p : Slot E.lim F.lim) (t : Formula e c E) (g : c.Hom d) :
    (t.growLim p).tr g = (t.tr g).growLim p := rfl

@[simp] theorem lim_eval_growLim [Slot.Core e.L]
    (p : Slot E.lim F.lim) (t : Formula e c E) (g : c.Hom d) :
    ((t.growLim p).eval g).lim =
      ((Slot.id (e.sec d).lim).tens p).cut (t.eval g).lim := by
  rw [growLim, lim_eval_mapLim, eval_cyl]
  dsimp only [extproj]
  rw [Slot.map_incR, Slot.of_fac]

end OAI.NumberTheory.BSD.C10.Formula
