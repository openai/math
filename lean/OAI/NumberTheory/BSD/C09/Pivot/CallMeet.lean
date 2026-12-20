module
public import OAI.NumberTheory.BSD.Prob.Degree.Basic
import OAI.NumberTheory.RankCircuits.Cash

set_option autoImplicit false
public section

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Degree
variable {L : Type*} [RankLat L]

/-- Bound the drop in the call on `U` caused by imposing `H`, via a call
above `H` at a higher strike. -/
theorem callOn_meet_le (D : Degree L) {U H X : L} (hH : D.reg H)
    (hU : U ≤ X) (hHX : H ≤ X) {s t : ℝ} (hst : s ≤ t) :
    D.callOn U s - D.callOn (U ⊓ H) s ≤
      D.callBetween H X t + (t - s)*(len U - len (U ⊓ H)) := by
  rw [sub_le_iff_le_add]
  apply D.callOn_le
  intro y hy hyU
  have h₁ := D.le_callOn (D.reg_inf hy hH) (inf_le_inf hyU le_rfl) s
  have h₂ := D.le_callBetween (D.reg_sup hy hH) le_sup_right
    (sup_le (hyU.trans hU) hHX) t
  have h₃ : len (y ⊔ H) - len H ≤ len U - len (U ⊓ H) := by
    cash only [len_mono (sup_le_sup hyU (le_refl H)), len_val U H]
  cash only [h₁, h₂, h₃, hst, D.supermod hy hH, len_val y H]

end OAI.NumberTheory.BSD.Degree
