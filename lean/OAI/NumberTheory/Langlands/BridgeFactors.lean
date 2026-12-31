module

public import OAI.NumberTheory.Langlands.BridgeDefs
public import OAI.NumberTheory.Langlands.WD.WDArtinDefs
public import OAI.NumberTheory.Langlands.Param.FiniteArtinDefs
public import OAI.NumberTheory.Langlands.WDPurity
public import OAI.NumberTheory.Langlands.UnitaryDefs
import OAI.NumberTheory.Langlands.ParamBridge
import OAI.NumberTheory.Langlands.WD.WDEuler
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.AverageParam
import OAI.NumberTheory.Langlands.SwanParam
import OAI.NumberTheory.Langlands.ParamBlocks
import OAI.NumberTheory.Langlands.Param.TimeUnitary
import OAI.NumberTheory.Langlands.ComplexOps

/-!
# Local invariants of pairs and parameters agree

We compare underlying Weil representations, Euler polynomials, conductors and purity.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open WeilDegree

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]

namespace WD

variable (D : WD ℂ W)

theorem weilPart_toParam :
    D.toParam.weilPart = D.r.toParam D.openKer.isContinuous := by
  induction D using centered_induction with
  | congr A B h ih =>
    rw [(toParam_eq_iff ..).mpr h, ih]
    exact Param.ext (B.char_fss.symm.trans (h.r.char.symm.trans A.char_fss))
  | pi X ih =>
    rw [toParam_pi, Param.weilPart_sum]
    simp only [ih]
    exact (FRep.toParam_pi _).symm
  | centered X hx m =>
    rw [toParam_centered, Param.weilPart_sp, ← Fin.sum_univ_eq_sum_range]
    have e : (centered X hx m).r =
        FRep.pi fun i : Fin (m+1) => X.normTwist (-(m : ℂ) / 2 + i.val) := by
      rw [centered, r_string]
      simp only [← FRep.normTwist_intCast, Int.cast_natCast, FRep.normTwist_normTwist]
    simp only [← FRep.toParam_normTwist hx]
    rw [← FRep.toParam_pi]
    exact Param.ext (congrArg FRep.char e.symm)

theorem kerPart_toParam :
    D.toParam.kerPart = D.ker.toParam D.openKer_ker.isContinuous := by
  induction D using centered_induction with
  | congr A B h ih =>
    rw [(toParam_eq_iff ..).mpr h, ih]
    have e := h.ker.char
    rw [ker_fss, ker_fss, FRep.char_fss, FRep.char_fss] at e
    exact Param.ext e.symm
  | pi X ih =>
    rw [toParam_pi, Param.kerPart_sum]
    simp only [ih]
    rw [← FRep.toParam_pi]
    exact (ker_pi X).symm.toParam _ _
  | centered X hx m =>
    rw [toParam_centered, Param.kerPart_sp, ← FRep.toParam_normTwist hx]
    exact (ker_centered ..).symm.toParam _ _

theorem isContinuous_eulerPart : D.eulerPart.IsContinuous :=
  (D.openKer_ker.sub _).isContinuous

theorem eulerPart_toParam :
    D.toParam.eulerPart = D.eulerPart.toParam D.isContinuous_eulerPart := by
  rw [Param.eulerPart, kerPart_toParam]
  exact FRep.fixed_toParam ..

theorem eulerRoots_toParam : D.toParam.eulerRoots = D.eulerRoots := by
  rw [Param.eulerRoots, eulerPart_toParam, FRep.roots_toParam]
  rfl

theorem euler_toParam : D.toParam.euler = D.euler := by
  rw [Param.euler_eq, euler_eq, eulerRoots_toParam]

theorem unramified_toParam : D.toParam.Unramified ↔ D.Unramified := by
  rw [unramified_iff, ← Param.dim_eulerPart_eq, dim_toParam, eulerPart_toParam, FRep.dim_toParam]

theorem artin_toParam [UpperRam W] : D.toParam.artin = D.artin := by
  rw [Param.artin, dim_toParam, weilPart_toParam, FRep.swan_toParam, eulerPart_toParam,
    FRep.dim_toParam]
  rfl

end WD

theorem FRep.unitary_toParam {X : FRep ℂ W} (hx : X.IsContinuous) :
    (X.toParam hx).Unitary ↔ X.Weighs Scale.complex 0 := by
  have h : HasTime.time (frob W) ≠ 0 := by
    have hq : (1 : ℝ) < q W := by exact_mod_cast one_lt_q (W := W)
    simpa [time_eq] using (Real.log_pos hq).ne'
  rw [Param.unitary_iff _ _ h, FRep.roots_toParam, FRep.Weighs, zero_div, Real.rpow_zero]
  rfl

namespace WD

variable (D : WD ℂ W)

theorem unitary_toParam : D.toParam.Unitary ↔ D.CPure 0 := by
  rw [Param.unitary_iff_multSp, cpure_iff_centerTop]
  refine forall_congr' fun m => ?_
  rw [multSp_toParam, ← FRep.toParam_normTwist (D.openKer_top m), FRep.unitary_toParam]
  rfl

theorem cpure_iff_unitary (w : ℝ) :
    D.CPure w ↔ (D.toParam.twist (-(w : ℂ) / 2)).Unitary := by
  rw [← toParam_twist, unitary_toParam]
  exact D.cpure_iff_zero

namespace Class

variable (x : Class ℂ W)

theorem eulerRoots_toParam : x.toParam.eulerRoots = x.eulerRoots := x.out.eulerRoots_toParam

theorem euler_toParam : x.toParam.euler = x.euler := x.out.euler_toParam

theorem unramified_toParam : x.toParam.Unramified ↔ x.Unramified := x.out.unramified_toParam

theorem artin_toParam [UpperRam W] : x.toParam.artin = x.artin := x.out.artin_toParam

theorem unitary_toParam : x.toParam.Unitary ↔ x.out.CPure 0 := x.out.unitary_toParam

end Class
end WD

namespace Param

variable [TotallyDisconnectedSpace W] (P : Param (W × SU2))

theorem eulerRoots_wd : P.wd.eulerRoots = P.eulerRoots := by
  rw [← WD.Class.eulerRoots_toParam, toParam_wd]

theorem euler_wd : P.wd.euler = P.euler := by
  rw [← WD.Class.euler_toParam, toParam_wd]

theorem unramified_wd : P.wd.Unramified ↔ P.Unramified := by
  rw [← WD.Class.unramified_toParam, toParam_wd]

theorem artin_wd [UpperRam W] : P.wd.artin = P.artin := by
  rw [← WD.Class.artin_toParam, toParam_wd]

theorem cpure_wd : P.wd.out.CPure 0 ↔ P.Unitary := by
  rw [← WD.Class.unitary_toParam, toParam_wd]

end Param
end OAI.NumberTheory.Langlands
