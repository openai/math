module

public import OAI.NumberTheory.BSD.C06.Poly.EulerAPI
public import OAI.NumberTheory.BSD.C06.LexCut.Width
public import OAI.NumberTheory.BSD.C14.Dual.Basic

/-!
# Euler polynomial of dual length
-/

public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR OrderDual
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.LexMod.Cut

variable {C : Stage} {E : Geo} {J : Scope}
variable {F : LexMod (widthChart E J) C}

abbrev dualEuler (X : F.Cut) := F.volEuler - X.sub.volEuler

lemma dualEuler_on (X : F.Cut) : X.dualEuler.On J :=
  (EP.space J).sub_mem F.volEuler_on X.sub.volEuler_on

variable [EP.EulerAPI]
variable {W : Width} {X Y : F.Cut}

lemma dualEuler_eval (hf : F.Good W) (hx : X.Good W) :
    X.dualEuler W = len (toDual (X.eval W)) := by
  rw [dualEuler, EP.Poly.sub_apply, F.volEuler_eval hf, X.sub.volEuler_eval hx, sub_eval_vol]
  rfl

lemma dualEuler_nonneg (hf : F.Good W) (hx : X.Good W) :
    X.dualEuler.Nonneg W := by
  refine volEuler_sub_nonneg hx hf fun V _ _ _ => ?_
  rw [sub_eval_vol]
  exact len_mono le_top

lemma dualEuler_anti (hx : X.Good W) (hy : Y.Good W) (h : X ≤ Y) :
    (X.dualEuler - Y.dualEuler).Nonneg W := by
  rw [dualEuler, dualEuler, sub_sub_sub_cancel_left]
  refine volEuler_sub_nonneg hx hy fun V _ _ _ => ?_
  rw [sub_eval_vol, sub_eval_vol]
  exact len_mono (eval_mono h V)

end OAI.NumberTheory.BSD.LexMod.Cut
