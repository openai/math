module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Action.Measured
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Sub

/-! # Generic evaluations of restrictions -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR
variable (W : Coh) [W.Here] (P : GoodSet) [W.RRegular P]

theorem measured_gv (i : SlotV) :
    (W.gv P i).Measured (Length.charge W.G) i.scale :=
  .of_obj fun X _ => W.rk_gv i X

theorem len_gv {X : (W.R P).Ob} {U} (i : SlotV) (u : U ≤ X.full) :
    len ((W.gv P i).cut U) = len U * i.scale :=
  (W.measured_gv P i).cut (by wt) u

theorem reflects_gv {i : SlotV} (hi : 0 < i.scale) : (W.gv P i).Reflects :=
  (W.measured_gv P i).reflects hi.ne'

theorem reflects_vertex {i : SlotV} (hi : 0 < i.scale) :
    (W.vertex P i).Reflects where
  le_of _ _ _ u v e :=
    (W.reflects_gv P hi).le_of (by wt) u v (W.η.cut_mono e)

theorem reflects_vertex_one : (W.vertex P (.tape 1)).Reflects :=
  W.reflects_vertex P (by simp)

-- Not instances: gv is an abbreviation with η.comp head.
theorem lp_gv_one : (W.gv P (.tape 1)).LengthPreserving := by
  apply Sheet.Map.Measured.lp
  simpa using W.measured_gv P (.tape 1)

end OAI.NumberTheory.BSD.RADCOM.Coh
