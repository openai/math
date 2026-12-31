module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GroupingKit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat

/-!
# Grouping of specializations in dense arithmetic
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R : Arith} [IsDense R] {u : R.Place}

lemma Place.Groups.dense_spec [GroupingSpec R] {ι : Type} {v : ι → R.Place}
    (h : u.Groups v) (s : Specialization u) [s.Good]
    (t : ∀ i, Specialization (v i)) (g : ∀ i, (t i).Good) : s.Groups t := by
  obtain ⟨r,_,_,hr⟩ := h.exists_spec t g
  refine ⟨h,fun i a b A X => ?_⟩
  have e : s.sp a b A = r.sp a b A := by
    apply (s.continuous_sp a b A).ext_on A.dense (r.continuous_sp ..)
    intro Y hY
    exact (s.sp_eq_spRat a b hY).trans (r.sp_eq_spRat a b hY).symm
  rw [e]
  exact hr i a b A X

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
