module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalAdm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Run
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Frame

/-!
The literal-matrix budget at a finite prime.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open OC Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {P Q : s.ι → Set (QpBar p)}

namespace LocalAdm

theorem bool : LocalAdm s (fun _ => ({0, 1} : Set (QpBar p))) where
  fixed := .of_forall fun E => .of_forall fun _ => by
    rintro _ (rfl | rfl)
    · exact E.zero_mem
    · exact E.one_mem
  bound := ⟨0, .of_forall fun _ => by
    rintro _ (rfl | rfl)
    · exact grade_zero
    · rw [neg_zero, zero_mul]
      exact grade_one⟩

theorem union (h : LocalAdm s P) (j : LocalAdm s Q) :
    LocalAdm s (fun i => P i ∪ Q i) where
  fixed := by
    filter_upwards [h.fixed, j.fixed] with E e f
    filter_upwards [e, f] with i hi ji
    exact Set.union_subset hi ji
  bound := by
    obtain ⟨C, hC⟩ := h.bound
    obtain ⟨D, hD⟩ := j.bound
    use max C D
    filter_upwards [hC, hD] with i hi ji x
    rintro (hx | hx)
    · exact (hi x hx).mono (mul_le_mul_of_nonneg_right
        (neg_le_neg (le_max_left _ _)) (Nat.cast_nonneg _))
    · exact (ji x hx).mono (mul_le_mul_of_nonneg_right
        (neg_le_neg (le_max_right _ _)) (Nat.cast_nonneg _))

theorem mul (h : LocalAdm s P) (j : LocalAdm s Q) :
    LocalAdm s (fun i => Set.image2 (· * ·) (P i) (Q i)) where
  fixed := by
    filter_upwards [h.fixed, j.fixed] with E e f
    filter_upwards [e, f] with i hi ji
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact E.mul_mem (hi hx) (ji hy)
  bound := by
    obtain ⟨C, hC⟩ := h.bound
    obtain ⟨D, hD⟩ := j.bound
    use C + D
    filter_upwards [hC, hD] with i hi ji
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [neg_add, add_mul]
    exact (hi x hx).mul (ji y hy)

theorem closure (h : LocalAdm s P) :
    LocalAdm s (fun i => (AddSubgroup.closure (P i) : Set (QpBar p))) where
  fixed := by
    filter_upwards [h.fixed] with E e
    filter_upwards [e] with i hi
    exact (AddSubgroup.closure_le (K := E.toSubfield.toAddSubgroup)).mpr hi
  bound := by
    obtain ⟨C, hC⟩ := h.bound
    use C
    filter_upwards [hC] with i hi x hx
    exact AddSubgroup.closure_induction hi grade_zero (fun _ _ _ _ => Grade.add)
      (fun _ _ => Grade.neg) hx

theorem add (h : LocalAdm s P) (j : LocalAdm s Q) :
    LocalAdm s (fun i => Set.image2 (· + ·) (P i) (Q i)) := by
  refine (h.union j).closure.mono (.of_forall fun i => ?_)
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact (AddSubgroup.closure _).add_mem
    (AddSubgroup.subset_closure (Or.inl hx)) (AddSubgroup.subset_closure (Or.inr hy))

end LocalAdm

/-- Local size and admissibility tests. -/
def localBudget (f : Oscillator.Frame s) (p : ℕ) [Fact p.Prime] : Literal.Budget s (QpBar p) where
  adm := LocalAdm s
  le i x c := Grade x (-c * f.k i)
  adm_mono := LocalAdm.mono
  adm_bool := LocalAdm.bool
  adm_union := LocalAdm.union
  adm_add := LocalAdm.add
  adm_mul := LocalAdm.mul
  adm_sum {P} h A := by
    refine h.closure.mono (.of_forall fun i => ?_)
    rintro _ ⟨f, hf, rfl⟩
    let := Fintype.ofFinite (A.Row i)
    rw [finsum_eq_sum_of_fintype]
    exact (AddSubgroup.closure (P i)).sum_mem (fun a _ => AddSubgroup.subset_closure (hf a))
  le_mono hx h := hx.mono (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _))
  le_zero _ _ := grade_zero
  le_one _ := by
    rw [neg_zero, zero_mul]
    exact grade_one

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
