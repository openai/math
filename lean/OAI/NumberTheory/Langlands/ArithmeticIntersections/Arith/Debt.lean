module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Owes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacitySb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Owes.OwesBasic

/-!
# Cost for imposing a constraint
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac

/-- Penalty: loss in χ after imposing the constraint, taking infimum
over permitted restrictions. -/
def debt (R : Arith) (v : ℝ) {X : R.C} (U L : Sb X) :=
  R.chi v U.obj - R.capacity v (U ⊓ L).obj

variable {R : Arith} [R.Coherent] {X : R.C} {v a : ℝ} {U V L : Sb X}

theorem Owes.bounds_debt (h : R.Owes v U L a) : R.debt v U L ≤ a :=
  let ⟨_, hu, hl, hc⟩ := h
  (sub_le_sub_left (R.chi_le_capacity_obj v (le_inf hu hl)) _).trans hc

omit [R.Coherent] in
theorem le_debt (h : ∀ c, R.Owes v U L c → a ≤ c) : a ≤ R.debt v U L :=
  le_sub_comm.mp (R.capacity_obj_le fun _ hq =>
    le_sub_comm.mp (h _ ⟨_, hq.trans inf_le_left, hq.trans inf_le_right, le_rfl⟩))


omit [R.Coherent] in
theorem debt_nonneg (hv : 0 ≤ v) (hu : NeutralObj U.obj) : 0 ≤ R.debt v U L :=
  le_debt fun _ h => h.nonneg hv hu

theorem debt_sup (hv : 0 ≤ v) (n : NeutralObj (U ⊓ V).obj) :
    R.debt v (U ⊔ V) L ≤ R.debt v U L + R.debt v V L := by
  refine sub_le_iff_le_add.mp (le_debt fun _ h => ?_)
  rw [sub_le_iff_le_add]
  refine sub_le_iff_le_add'.mp (le_debt fun _ g => sub_le_iff_le_add'.mpr ?_)
  simpa only [sup_idem] using (h.sup g hv n).bounds_debt

theorem debt_le (hv : 0 ≤ v) (n : NeutralObj (U ⊔ V).obj) :
    R.debt v U L ≤ R.chi v (U ⊔ V).obj - R.chi v V.obj + R.debt v V L :=
  sub_le_iff_le_add'.mp (le_debt fun _ g => sub_le_iff_le_add'.mpr
    (((g.enlarge le_sup_right).shrink hv n le_sup_left).bounds_debt))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
