module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Ell.Elliptic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEulerDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Geometric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Cup

/-!
# The elliptic constituent of the extension
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
open Plate Plate.ExtQ Plate.Rzn TensorProduct Filter Module
open scoped _root_.Topology

open Common

namespace Ell

local notation "q" => algebraMap ℚ Qbar

/-- Kernel of the extension: H¹(E)(m). -/
abbrev kernel (E : EC ℚ) (m : ℕ) : Rzn (Space E.toAV q) :=
  (page E.toAV q).twist m

variable (E : EC ℚ)

theorem L_ne {m : ℕ} (hm : 2 ≤ m) : E.L m ≠ 0 := by
  apply E.eulerCompatible.good.L_ne_zero
  rw [Complex.sub_re,Complex.natCast_re,Complex.one_re]
  linarith [show (2:ℝ) ≤ m by exact_mod_cast hm]

theorem kernel_odd (m) : OddPlane (kernel E m) :=
  (page_odd E q (Subsingleton.elim ..)).twist _

theorem kernel_f {m} (hm : 2 ≤ m) : (kernel E m).F 0 = ⊥ := by
  rw [kernel,twist_F,zero_add]
  exact E.qp.realizeN_f_eq_bot q (by omega)

theorem kernel_range (m) : RangeWt (kernel E m) (target m) (target m) := by
  simpa [target] using (page_hol E q).weight.twist m

theorem kernel_global (m) : (kernel E m).Global :=
  (E.qp.realizeN_global q 1).twist _

/-- Disjointness; isogenies to avoid are only over ℚ, not geometric. -/
theorem kernel_apart (F : EC ℚ) {m n} (hd : m = n → ¬ E.toGS.Isogenous F.toGS) :
    Apart (kernel E m).rhoC (kernel F n).rhoC := by
  apply (kernel_odd E m).apart (kernel_odd F n) (kernel_global E m) (kernel_global F n)
    (kernel_range E m) (kernel_range F n)
  rintro rfl f hf
  apply hd rfl
  obtain ⟨s,t,h⟩ := exists_tine F E q
  apply GS.Isogenous.symm
  refine h.isogenous f.toLinearMap ?_ ?_
  · intro he
    apply t.ne
    apply f.injective
    rw [map_zero]
    exact DFunLike.congr_fun he t.v
  · intro g x
    have e := hf g x
    rw [kernel,kernel,rhoC_twist,rhoC_twist,LinearMap.smul_apply,
      LinearMap.smul_apply,map_smul] at e
    exact smul_right_injective _ (zpow_ne_zero _ (cycC_ne_zero _)) e

end Ell

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
