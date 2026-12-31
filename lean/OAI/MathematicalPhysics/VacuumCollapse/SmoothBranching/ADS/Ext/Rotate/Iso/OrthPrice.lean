module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Core

/-!
# Price invariance for orthogonal momentum action
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso

set_option autoImplicit false

public section

open ZoomCalc
open scoped Matrix
variable [Zoom] (i : Iso)

theorem price_m : Price 0 i.m := by
  intro j k
  apply Price.one.of_abs_le
  rw [abs_one, ← sq_le_one_iff_abs_le_one, sq]
  calc
    _ ≤ ∑ l, i.m l k * i.m l k :=
      Finset.single_le_sum (f := fun l => i.m l k * i.m l k)
        (fun l _ => mul_self_nonneg _) (Finset.mem_univ j)
    _ = (i.mᵀ * i.m) k k := rfl
    _ = 1 := by rw [i.orth, Matrix.one_apply_eq]

theorem price_m_mulVec {x p} : Price p (i.m *ᵥ x) ↔ Price p x :=
  ⟨fun h => by simpa [Matrix.mulVec_mulVec, i.orth] using i.symm.price_m.mulVec h,
    fun h => by simpa only [zero_add] using i.price_m.mulVec h⟩

theorem high_m_mulVec {x p} : High p (i.m *ᵥ x) ↔ High p x := by
  simp only [High, price_m_mulVec]

theorem exactPrice_m_mulVec {x p} : ExactPrice p (i.m *ᵥ x) ↔ ExactPrice p x :=
  ⟨fun h => ⟨i.price_m_mulVec.mp h.price, mt i.high_m_mulVec.mpr h.low⟩,
    fun h => ⟨i.price_m_mulVec.mpr h.price, mt i.high_m_mulVec.mp h.low⟩⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso
