module

public import OAI.NumberTheory.BSD.C09.Quaternion.Defs
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.BSD.C09.Quaternion.Sums

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Quaternion Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace OAI.NumberTheory.BSD

variable {ι : Type*}

def QCol.ofInt (w : ι → ℤ) : QCol ι :=
  ofFun fun i => (w i : ℍ)

theorem QCol.ofInt_apply (w : ι → ℤ) (i u) : ofInt w i u = w i := rfl

namespace C11

/-- A direction supported on a specified row. -/
def oneRow (i : ι) (w : Fin 2 → ℤ) : ι × Fin 2 → ℤ := by
  classical
  exact fun e => if e.1 = i then w e.2 else 0

theorem oneRow_apply [DecidableEq ι] (i : ι) (w : Fin 2 → ℤ) (j k) :
    oneRow i w (j,k) = if j = i then w k else 0 := by
  unfold oneRow; congr

/-- A test supported orthogonal to an integral direction. -/
def Transverse [Fintype ι] (w : ι → ℤ) (t : QHerm ι) : Prop :=
  t.m * QCol.ofInt w = 0

variable [Fintype ι]

theorem transverse_zero (w : ι → ℤ) : Transverse w 0 := by
  simp [Transverse]

theorem transverse_rankOne (w : ι → ℤ) (x : QCol ι) :
    Transverse w (.rankOne x) ↔ xᴴ * QCol.ofInt w = 0 := by
  rw [Transverse, ← QHerm.eval_eq_zero_iff (QHerm.rankOne_nonneg _), QHerm.eval_rankOne]
  simp

end C11

variable [Fintype ι]

namespace QHerm

variable {A : QHerm ι}

theorem eq_nonneg_smul_rankOne (hA : 0 ≤ A) (w : QCol ι)
    (h : ∀ x : QCol ι, xᴴ * w = 0 → A.eval x = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ c • rankOne w = A := by
  classical
  by_cases hw : w = 0
  · refine ⟨0, le_rfl, ext_eval fun x => ?_⟩
    rw [zero_smul, eval_zero, h x (by rw [hw, Matrix.mul_zero])]
  obtain ⟨i, hi⟩ : ∃ i, w i () ≠ 0 := by
    by_contra! hn
    exact hw (Matrix.ext fun i _ => hn i)
  let y : QCol ι := Matrix.single i () (star (w i ()))⁻¹
  have hy : yᴴ * w = 1 := by
    have hh : wᴴ * y = 1 := by
      ext ⟨⟩ ⟨⟩ : 1
      rw [Matrix.mul_single_apply_same, Matrix.one_apply_eq]
      exact mul_inv_cancel₀ (star_ne_zero.mpr hi)
    simpa using congrArg Matrix.conjTranspose hh
  refine ⟨A.eval y, nonneg_iff.mp hA _, ext_eval fun x => ?_⟩
  rw [← cong_scalar, ← cong_col, cong_cong, eval_cong]
  have hm := h ((w * yᴴ)ᴴ * x - x) (by simp [Matrix.sub_mul, Matrix.mul_assoc, hy])
  rw [eval_eq_zero_iff hA, Matrix.mul_sub, sub_eq_zero] at hm
  rw [eval_eq_inner, hm, inner_symm, hm, eval_eq_inner]

theorem mem_span_rankOne_of_orthogonal (hA : 0 ≤ A) (w : QCol ι)
    (h : ∀ t : QHerm ι, 0 ≤ t → t.m * w = 0 → ⟪A,t⟫ = 0) :
    A ∈ Submodule.span ℝ {rankOne w} := by
  obtain ⟨c, _, hc⟩ := eq_nonneg_smul_rankOne hA w (by
    intro x hx
    rw [← inner_rankOne]
    exact h _ (rankOne_nonneg x) (by rw [rankOne_m, Matrix.mul_assoc, hx, Matrix.mul_zero]))
  exact Submodule.mem_span_singleton.mpr ⟨c, hc⟩


omit [Fintype ι] in
theorem eq_zero_of_span_rankOne_of_asymmetric_zero
    {x y : QCol ι} (hx : A ∈ Submodule.span ℝ {rankOne x})
    (hy : A ∈ Submodule.span ℝ {rankOne y})
    (i : ι) (hxi : x i () = 0) (hyi : y i () ≠ 0) : A = 0 := by
  have hdz : A.diag i = 0 := by
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp [diag_smul, diag_rankOne, hxi]
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hd : d = 0 := by simpa [diag_smul, diag_rankOne, hyi] using hdz
  rw [hd, zero_smul]

end QHerm

namespace C11.Lift

omit [Fintype ι]

/-- Matrices diagonal in directions of `b`, row by row. -/
def diagSpan (ι : Type*) (b : Fin 2 → Fin 2 → ℤ) :
    Submodule ℝ (QHerm (ι × Fin 2)) :=
  Submodule.span ℝ
    {A | ∃ (i : ι) (k : Fin 2), A = QHerm.rankOne (QCol.ofInt (oneRow i (b k)))}

variable {A : QHerm (ι × Fin 2)}

theorem mem_diagSpan (b : Fin 2 → Fin 2 → ℤ) (i : ι) (k : Fin 2) :
    QHerm.rankOne (QCol.ofInt (oneRow i (b k))) ∈ diagSpan ι b :=
  Submodule.subset_span (show ∃ _ _, _ from ⟨i, k, rfl⟩)

private theorem diagSpan_standard (h : A ∈ diagSpan ι (fun k => Pi.single k 1))
    {i j : ι × Fin 2} (hne : i ≠ j) : A i j = 0 := by
  classical
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨s,k,rfl⟩ := ha
    rcases i with ⟨i,f⟩; rcases j with ⟨j,g⟩
    simp [QHerm.rankOne_apply, QCol.ofInt_apply, oneRow_apply, Pi.single_apply]
    grind
  | zero => rfl
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

private theorem diagSpan_sheared (a : Fin 2)
    (h : A ∈ diagSpan ι (fun k => if k = a then (1 : Fin 2 → ℤ) else Pi.single k 1))
    (i : ι) : A (i,a) (i,a) = A (i,a) (i,a.rev) := by
  classical
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,k,rfl⟩ := hx
    simp only [QHerm.rankOne_apply, QCol.ofInt_apply, oneRow_apply]
    by_cases hk : a = k
    · subst k; simp
    · simp [Ne.symm hk, hk]
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

theorem eq_zero_of_mem_diagSpan
    (h : ∀ b : Fin 2 → Fin 2 → ℤ, IsUnit (b 0 0 * b 1 1 - b 0 1 * b 1 0) →
      A ∈ diagSpan ι b) :
    A = 0 := by
  have hdiag := h (fun k => Pi.single k 1) (by simp)
  ext i j : 2
  change A i j = 0
  by_cases hij : i = j
  · subst j
    obtain ⟨i,a⟩ := i
    rw [diagSpan_sheared a (h _ (by fin_cases a <;> simp))]
    exact diagSpan_standard hdiag (fun e =>
      (show a ≠ a.rev by fin_cases a <;> decide) (congrArg Prod.snd e))
  · exact diagSpan_standard hdiag hij

end C11.Lift
end OAI.NumberTheory.BSD
