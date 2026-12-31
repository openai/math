module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Evaluation minors and rank

A matrix (possibly infinite) over a field has column rank at least n
iff there is a nonzero n-by-n minor.
-/

set_option autoImplicit false

namespace OAI.LinearAlgebra.Langlands

variable {K V X Y : Type*} {n : ℕ}

open Cardinal

private theorem cast_le_mk_fin : (n : Cardinal) ≤ #X ↔ Nonempty (Fin n ↪ X) := by
  rw [← lift_mk_le']
  simp

public theorem nat_le_rank_span_range_iff
    [DivisionRing K] [AddCommGroup V] [Module K V] {v : Y → V} :
    (n : Cardinal) ≤ Module.rank K (Submodule.span K (Set.range v)) ↔
      ∃ y : Fin n → Y, LinearIndependent K (v ∘ y) := by
  constructor
  · obtain ⟨t, ht, hst, hi⟩ := exists_linearIndependent K (Set.range v)
    rw [← hst, rank_span_set hi, cast_le_mk_fin]
    rintro ⟨e⟩
    choose y hy using (fun i => ht (e i).property)
    refine ⟨y, ?_⟩
    have he : v ∘ y = Subtype.val ∘ e := funext hy
    rw [he]
    exact hi.comp _ e.injective
  · rintro ⟨y, hy⟩
    apply le_trans _ (Submodule.rank_mono (Submodule.span_mono (Set.range_comp_subset_range y v)))
    rw [rank_span hy, cast_le_mk_fin]
    exact ⟨(Equiv.ofInjective _ hy.injective).toEmbedding⟩

section

variable [CommRing K] [IsDomain K]

public theorem linearIndependent_iff_eval_det
    {v : Fin n → X → K} :
    LinearIndependent K v ↔
      ∃ x : Fin n → X, (Matrix.of fun i j => v j (x i)).det ≠ 0 := by
  constructor
  · induction n with
    | zero => exact fun _ => ⟨Fin.elim0, by simp⟩
    | succ n ih =>
      intro hv
      obtain ⟨x, hx⟩ := ih (hv.comp Fin.succ (Fin.succ_injective n))
      let B (j : Fin (n+1)) := Matrix.of fun i k => v (j.succAbove k) (x i)
      let c (j : Fin (n+1)) := (-1) ^ j.val * (B j).det
      by_contra! he
      have hc : ∑ j, c j • v j = 0 := by
        funext z
        rw [Finset.sum_apply]
        have h := he (Fin.cons z x)
        rw [Matrix.det_succ_row_zero] at h
        refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
        simp only [Matrix.of_apply, Fin.cons_zero, Pi.smul_apply, smul_eq_mul, c]
        rw [mul_right_comm]
        congr 2
      have h0 := Fintype.linearIndependent_iff.mp hv c hc 0
      apply hx
      simpa [c, B] using h0
  · rintro ⟨x,hx⟩
    exact LinearIndependent.of_comp (LinearMap.pi fun i => LinearMap.proj (x i))
      (Matrix.linearIndependent_cols_of_det_ne_zero hx)


end

variable [Field K] {v : Y → X → K}

/-- Column rank is ≥ n iff some n-by-n evaluation determinant is nonzero. -/
public theorem nat_le_rank_iff_eval_det :
    (n : Cardinal) ≤ Module.rank K (Submodule.span K (Set.range v)) ↔
      ∃ (y : Fin n → Y) (x : Fin n → X),
        (Matrix.of fun i j => v (y j) (x i)).det ≠ 0 := by
  rw [nat_le_rank_span_range_iff]
  exact exists_congr fun y => linearIndependent_iff_eval_det

public theorem rank_le_nat_iff_eval_det :
    Module.rank K (Submodule.span K (Set.range v)) ≤ (n : Cardinal) ↔
      ∀ (y : Fin (n+1) → Y) (x : Fin (n+1) → X),
        (Matrix.of fun i j => v (y j) (x i)).det = 0 := by
  rw [← not_lt, ← Order.succ_le_iff, Cardinal.succ_natCast, ← Nat.cast_succ,
    nat_le_rank_iff_eval_det]
  simp

end OAI.LinearAlgebra.Langlands
