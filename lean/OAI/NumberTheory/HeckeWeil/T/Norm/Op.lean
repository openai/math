module
public import OAI.NumberTheory.HeckeWeil.T.Norm.Scalar

/-!
# Operator norms

Operator costs as optimal bounds on change in mass (or marks); some estimates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.ExtendedRiemannHypothesis (soft)
open scoped Classical

namespace Tariff

variable {K X Y : Type} [Field K] (C : Tariff K) [Finite X] [Finite Y]

omit [Finite Y] in
lemma ratio_le (s : X → ℝ) (t : Y → ℝ) (A : Matrix Y X K) (T) (c) :
    C.Fs t (mv A T) / C.Fs s T ≤ C.uncharge c ↔
    C.marks t (mv A T) ≤ C.marks s T + c := by
  rw [← C.uncharge_strictMono.le_iff_le (a := C.marks ..), C.uncharge_marks,
    C.uncharge_add, C.uncharge_marks, mul_comm]
  by_cases h : T = 0
  · simp [h, C.uncharge_nonneg]
  exact div_le_iff₀ (C.Fs_pos _ h)

lemma toll_le_iff (s : X → ℝ) (t : Y → ℝ) (A : Matrix Y X K) (c) :
    C.toll s t A ≤ c ↔ ∀ T, C.marks t (mv A T) ≤ C.marks s T + c := by
  rw [toll, C.charge_le (Real.iSup_nonneg fun _ =>
    div_nonneg (C.Fs_nonneg ..) (C.Fs_nonneg ..)), ciSup_le_iff]
  · exact forall_congr' fun T => C.ratio_le ..
  · refine ⟨_, Set.forall_mem_range.mpr fun T =>
      (C.ratio_le ..).mpr (C.mv_bound s t A T)⟩

lemma marks_mv (s : X → ℝ) (t : Y → ℝ) (A : Matrix Y X K) (T) :
    C.marks t (mv A T) ≤ C.marks s T + C.toll s t A :=
  (C.toll_le_iff ..).mp le_rfl T

omit [Finite X] [Finite Y] in
/-- The unweighted toll. -/
irreducible_def feeOp (A : Matrix Y X K) : WithBot ℝ :=
  C.charge (C.op A)

omit [Finite X] [Finite Y] in
lemma feeOp_eq (A : Matrix Y X K) : C.feeOp A = C.toll 0 0 A :=
  by rw [feeOp]; exact (C.toll_zero_score A).symm

lemma feeOp_le (A : Matrix Y X K) (c) :
    C.feeOp A ≤ c ↔ ∀ T, C.mass (mv A T) ≤ C.mass T + c := by
  simp only [feeOp_eq, toll_le_iff, marks_zero_score]

lemma mass_mv (A : Matrix Y X K) (T) :
    C.mass (mv A T) ≤ C.mass T + C.feeOp A :=
  (C.feeOp_le ..).mp le_rfl T

lemma entry_toll (s : X → ℝ) (t : Y → ℝ) (A : Matrix Y X K) (y) (x) :
    C.scalar (A y x) + ↑(t y) ≤ ↑(s x) + C.toll s t A := by
  have h := (C.le_marks _ _ y).trans (C.marks_mv s t A (Pi.single x 1))
  simpa [marks_single] using h

lemma le_feeOp (A : Matrix Y X K) (y) (x) : C.scalar (A y x) ≤ C.feeOp A := by
  simpa [feeOp] using C.entry_toll 0 0 A y x

lemma toll_bound (s : X → ℝ) (t : Y → ℝ) (A : Matrix Y X K) :
    C.toll s t A ≤ C.marks (fun i : Y × X => t i.1 - s i.2) (fun i => A i.1 i.2) :=
  (C.toll_le_iff ..).mpr (C.mv_bound s t A)

lemma feeOp_bound (A : Matrix Y X K) :
    C.feeOp A ≤ C.mass (fun i : Y × X => A i.1 i.2) := by
  have h := C.toll_bound 0 0 A
  simp only [Pi.zero_apply] at h
  rw [show (fun i : Y × X => (0 : ℝ) - 0) = 0 by ext; simp, marks_zero_score] at h
  rw [feeOp_eq]; exact h

@[simp] lemma toll_eq_bot {s : X → ℝ} {t : Y → ℝ} {A : Matrix Y X K} :
    C.toll s t A = ⊥ ↔ A = 0 := by
  constructor
  · intro h
    ext y x
    simpa [h] using C.entry_toll s t A y x
  · rintro rfl
    exact bot_unique ((C.toll_le_iff ..).mpr (by simp))

@[simp] lemma feeOp_eq_bot {A : Matrix Y X K} : C.feeOp A = ⊥ ↔ A = 0 := by
  rw [feeOp_eq, toll_eq_bot]

lemma feeOp_ultra (h : ¬ C.arch) {A : Matrix Y X K} {c}
    (he : ∀ y x, C.scalar (A y x) ≤ c) : C.feeOp A ≤ c := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  apply (C.feeOp_bound A).trans
  rw [mass_eq, C.c_nonarch h, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
  exact Finset.sup_le fun _ _ => he _ _

lemma cold_scalar_nonpos (a : K) : (cold K).scalar a ≤ 0 := by
  by_cases h : a = 0
  · simp [h]
  · exact (cold_scalar h).le

lemma cold_feeOp_nonpos (A : Matrix Y X K) : (cold K).feeOp A ≤ 0 :=
  (cold K).feeOp_ultra not_false fun _ _ => cold_scalar_nonpos _

lemma cold_feeOp {A : Matrix Y X K} (h : A ≠ 0) : (cold K).feeOp A = 0 := by
  apply le_antisymm (cold_feeOp_nonpos A)
  contrapose! h
  ext y x
  by_contra ne
  exact h.not_ge ((cold_scalar ne).symm.le.trans ((cold K).le_feeOp A y x))

lemma feeOp_one [DecidableEq X] : C.feeOp (1 : Matrix X X K) ≤ 0 :=
  (C.feeOp_le ..).mpr (by simp)

lemma feeOp_mul {I : Type} [Fintype I] (B : Matrix Y I K) (A : Matrix I X K) :
    C.feeOp (B * A) ≤ C.feeOp A + C.feeOp B := by
  refine (C.feeOp_le ..).mpr fun T => ?_
  rw [mul_mv, ← add_assoc]
  exact (C.mass_mv B _).trans (add_le_add (C.mass_mv A _) le_rfl)

/-- One nonzero per column ⇒ operator cost bounded by maximum row mass. -/
lemma feeOp_rows {A : Matrix Y X K} (h : ∀ i j x, A i x ≠ 0 → A j x ≠ 0 → i = j)
    {c} (he : ∀ y, C.mass (A y) ≤ c) :
    C.feeOp A ≤ c := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  refine (C.feeOp_le ..).mpr fun T => ?_
  let U y x := if A y x = 0 then 0 else T x
  calc
    C.mass _ ≤ soft C.c (fun y => C.mass (U y) + c) := by
      rw [mass_eq]
      refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono C.c_nonneg fun y => ?_
      have e : mv A T y = ∑ x, A y x * U y x := by
        rw [mv_apply]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hy : A y x = 0 <;> simp [U, hy]
      rw [e]
      refine (C.dot_bound _ _ 0).trans ?_
      rw [neg_zero, marks_zero_score, marks_zero_score]
      exact add_le_add le_rfl (he y)
    _ ≤ C.mass T + c := by
      rw [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
      apply add_le_add _ le_rfl
      simp_rw [C.mass_eq]
      rw [← soft_prod _ (fun i : Y × X => C.scalar (U i.1 i.2))]
      apply soft_inj C.c_nonneg (fun i x => i.2 = x ∧ A i.1 x ≠ 0)
      · rintro ⟨y, x⟩
        by_cases hy : A y x = 0
        · simp [U, hy]
        · exact fun _ => ⟨x, ⟨rfl, hy⟩, by simp [U, hy]⟩
      · rintro ⟨i, x⟩ ⟨j, y⟩ z ⟨rfl, hi⟩ ⟨rfl, hj⟩
        exact Prod.ext (h _ _ _ hi hj) rfl

lemma mass_sparse {T : X → K} (h : ∀ x y, T x ≠ 0 → T y ≠ 0 → x = y)
    {c} (he : ∀ x, C.scalar (T x) ≤ c) : C.mass T ≤ c := by
  by_cases h0 : T = 0
  · simp [h0]
  let := Fintype.ofFinite X
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h0
  rw [mass_eq, soft_single _ x]
  · exact he x
  · exact fun y hy => C.scalar_eq_bot.mpr (by_contra fun ne => hy (h y x ne hx))

lemma feeOp_sparse {A : Matrix Y X K}
    (hr : ∀ y i j, A y i ≠ 0 → A y j ≠ 0 → i = j)
    (hc : ∀ i j x, A i x ≠ 0 → A j x ≠ 0 → i = j)
    {c} (he : ∀ y x, C.scalar (A y x) ≤ c) :
    C.feeOp A ≤ c :=
  C.feeOp_rows hc fun y => C.mass_sparse (hr y) (he y)

end Tariff

end OAI.NumberTheory.HeckeWeil.T
