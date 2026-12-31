module

public import OAI.NumberTheory.Langlands.BridgeDefs
public import OAI.NumberTheory.Langlands.WD.Class.WDClassIndDefs
public import OAI.NumberTheory.Langlands.Param.IndDefs
import OAI.NumberTheory.Langlands.ParamBridge
import OAI.NumberTheory.Langlands.WD.WDClassInd
import OAI.NumberTheory.Langlands.WD.WDIndFss
import OAI.NumberTheory.Langlands.WD.WDIndString
import OAI.NumberTheory.Langlands.ParamInd

/-!
# Compatibility of induction and the parameter of a pair
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open WeilDegree

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
  {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
  {f : W →ₜ* W'} [f.toMonoidHom.range.FiniteIndex]
  (hf : Param.GoodInd f) (hc : Compatible f.toMonoidHom)

namespace WD

theorem toParam_ind (D : WD ℂ W) :
    (D.ind f.toMonoidHom hc hf.isOpenMap).toParam = D.toParam.ind (f.prodMap (.id _)) := by
  induction D using centered_induction with
  | congr A B h ih =>
    rw [(toParam_eq_iff ..).mpr h, ← ih, toParam_eq_iff]
    exact (A.fss_ind _ _ _ hf.injective).trans
      ((h.ind ..).trans (B.fss_ind _ _ _ hf.injective).symm)
  | pi X ih =>
    rw [(ind_pi ..).toParam, toParam_pi, toParam_pi, Param.ind_sum]
    simp only [ih]
  | centered X hx m =>
    rw [(ind_centered ..).toParam, toParam_centered, toParam_centered,
      FRep.toParam_ind hf hx.isContinuous, Param.sp, Param.ind_box _ hf]
    rfl

theorem Class.toParam_ind (x : Class ℂ W) :
    (x.ind f.toMonoidHom hc hf.isOpenMap).toParam = x.toParam.ind (f.prodMap (.id _)) := by
  cases x
  rw [← cl_ind, toParam_cl, WD.toParam_ind hf, toParam_cl]

end WD

theorem Param.wd_ind [TotallyDisconnectedSpace W] [TotallyDisconnectedSpace W']
    (P : Param (W × SU2)) :
    (P.ind (f.prodMap (.id _))).wd = P.wd.ind f.toMonoidHom hc hf.isOpenMap := by
  have e := (P.ind (f.prodMap (.id _))).wd_eq_fss_iff (P.wd.ind f.toMonoidHom hc hf.isOpenMap)
  rw [WD.Class.toParam_ind hf, toParam_wd, WD.Class.fss_ind _ _ _ _ hf.injective,
    fss_wd] at e
  exact e.mpr rfl

end OAI.NumberTheory.Langlands
