module
public import OAI.NumberTheory.BSD.C03.ExtD.Trial.Defs
import OAI.NumberTheory.BSD.C03.ExtD.Trial.Basic
import OAI.NumberTheory.BSD.Cat.Cyl.AmbientBasic

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C03.ExtD

namespace Trial

open ShaFiniteness Stage
open scoped ShaFiniteness.AddSeed
open HeckeWeil.AR

variable {I : Input} (T : Trial I) {x y : I.S.Obj} {U : (I.m.obj x).Cut}

private lemma old_eq (U : (I.m.obj x).Cut) :
    T.A.old U =
      (T.A.model.mapIso (I.S.unitLeft x)).hom.map (T.A.weave ⊥ ⊤ U) := by
  rw [Cat.Ambient.weave, T.A.right_bot, T.A.right_top, bot_sup_eq, top_inf_eq]
  exact (T.A.left_unit _).symm

lemma reg_old (h : (I.cost.d x).reg U) : (T.cost.d x).reg (T.A.old U) := by
  rw [T.old_eq, T.cost.iso_reg]
  exact T.reg_weave (T.cost.d _).reg_bot (T.cost.d _).reg_top bot_le h

private lemma unit_one : len (⊤ : T.Cut I.S.unit) = 1 := by
  rw [len_top]
  exact (T.vol _).trans (I.m.unitIso.vol_eq.trans TensorVol.vol_unit)

lemma d_old (h : (I.cost.d x).reg U) : (I.cost.d x).d U ≤ (T.cost.d x).d (T.A.old U) := by
  rw [T.old_eq, T.cost.iso_d]
  have hh := T.d_weave (T.cost.d I.S.unit).reg_bot (T.cost.d _).reg_top bot_le h
  rw [Degree.d_bot, T.d_top, I.unit_top, len_bot, T.unit_one] at hh
  simpa only [zero_mul, sub_zero, one_mul, zero_add] using hh

lemma var_old {e : I.m.obj x ≅ₒ I.m.obj y} {L}
    (he : I.cost.StableVar x y e L) (h : (I.cost.d x).reg U) :
    (T.cost.d y).d (T.A.old (e.hom.map U)) - (T.cost.d x).d (T.A.old U) =
      (I.cost.d y).d (e.hom.map U) - (I.cost.d x).d U := by
  rw [T.old_eq, T.cost.iso_d, T.old_eq U, T.cost.iso_d,
    T.var_weave he (T.cost.d _).reg_bot (T.cost.d _).reg_top bot_le h,
    len_bot, T.unit_one, zero_mul, zero_add, sub_zero, one_mul]

end Trial

end OAI.NumberTheory.BSD.C03.ExtD
