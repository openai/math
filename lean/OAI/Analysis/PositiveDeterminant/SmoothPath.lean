import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-!
Every real matrix of positive determinant admits a smooth path from the identity along which the
determinant stays positive. A choice of basis gives the corresponding result for finite-dimensional
real vector spaces.
-/

/-! Used in extending diffeomorphism germs. -/

namespace OAI.Analysis.PositiveDeterminant

open Matrix
open scoped ContDiff
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Smooth path (parameter all of `ℝ`) from identity to `M` at `t=1`, staying in matrices of
positive determinant. -/
def SmoothlyJoinedToOne (M : Matrix ι ι ℝ) : Prop :=
  ∃ p : ℝ → Matrix ι ι ℝ, (∀ i j, ContDiff ℝ ∞ (fun t => p t i j)) ∧
    p 0 = 1 ∧ p 1 = M ∧ ∀ t, 0 < (p t).det

namespace SmoothlyJoinedToOne

lemma mul {A B : Matrix ι ι ℝ} (ha : SmoothlyJoinedToOne A) (hb : SmoothlyJoinedToOne B) :
    SmoothlyJoinedToOne (A * B) := by
  obtain ⟨p, dp, ip, xp, bp⟩ := ha
  obtain ⟨q, dq, iq, xq, bq⟩ := hb
  refine ⟨fun t => p t * q t, ?_, by simp [ip, iq], by simp [xp, xq],
    fun t => by rw [det_mul]; exact mul_pos (bp t) (bq t)⟩
  intro i j
  simp only [mul_apply]
  fun_prop

lemma of_transvection (i j : ι) (h : i ≠ j) (c : ℝ) :
    SmoothlyJoinedToOne (transvection i j c) := by
  refine ⟨fun t => transvection i j (t*c), ?_, by simp, by simp, ?_⟩
  · intro v w
    simp only [transvection, Matrix.add_apply, Matrix.single_apply]
    split <;> fun_prop
  · intro t
    rw [det_transvection_of_ne _ _ h]
    exact zero_lt_one

private lemma double_sign_flip (i j : ι) (hij : i ≠ j) :
    SmoothlyJoinedToOne (diagonal (fun k => if k = i ∨ k = j then (-1 : ℝ) else 1)) := by
  let p := of_transvection i j hij 1
  let q := of_transvection j i hij.symm (-2)
  have e : transvection i j (1 : ℝ) *
      (transvection j i (-2) * transvection i j 1) *
        transvection j i (-2) = diagonal
          (fun k => if k = i ∨ k = j then (-1 : ℝ) else 1) := by

    rw [Matrix.mul_assoc, Matrix.mul_assoc]
    ext k l
    by_cases ki : k = i
    · subst k
      simp only [transvection_mul_apply_same, transvection_mul_apply_of_ne _ _ _ _ hij,
        transvection_mul_apply_of_ne _ _ _ _ hij.symm]
      simp only [transvection, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply,
          diagonal_apply]
      split_ifs <;> grind
    by_cases kj : k = j
    · subst k
      simp only [transvection_mul_apply_same,
        transvection_mul_apply_of_ne _ _ _ _ hij.symm]
      simp only [transvection, Matrix.add_apply, Matrix.single_apply, Matrix.one_apply,
          diagonal_apply]
      split_ifs <;> grind
    simp only [transvection_mul_apply_of_ne _ _ _ _ ki,
      transvection_mul_apply_of_ne _ _ _ _ kj]
    simp [transvection, Matrix.one_apply, diagonal_apply, ki, kj, Ne.symm kj]
  rw [← e]
  exact (p.mul (q.mul p)).mul q

lemma det_pos {A : Matrix ι ι ℝ} (a : SmoothlyJoinedToOne A) : 0 < A.det := by
  obtain ⟨_, _, _, rfl, h⟩ := a; exact h 1

private lemma diagonal_of_pos_entries (d : ι → ℝ) (h : ∀ i, 0 < d i) :
    SmoothlyJoinedToOne (diagonal d) := by
  let c (t : ℝ) (i : ι) := (1 - Real.smoothTransition t) + Real.smoothTransition t * d i
  refine ⟨fun t => diagonal (c t), ?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [diagonal_apply, c]
    split; exacts [ContDiff.add (contDiff_const.sub Real.smoothTransition.contDiff)
      (Real.smoothTransition.contDiff.mul contDiff_const), contDiff_const]
  · ext i j; simp [diagonal_apply, c, Matrix.one_apply]
  · ext i j; simp [diagonal_apply, c]
  intro t
  rw [det_diagonal]
  refine Finset.prod_pos fun i _ => ?_
  unfold c
  rcases (Real.smoothTransition.nonneg t).eq_or_lt with e|e
  · simp [← e]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (Real.smoothTransition.le_one _))
    (mul_pos e (h i))

private lemma diagonal_induction (j : ι) (S : Finset ι) (jS : j ∉ S) (d : ι → ℝ)
    (h : 0 < (diagonal d).det)
    (q : ∀ k, k ∉ S → k ≠ j → 0 < d k) :
    SmoothlyJoinedToOne (diagonal d) := by
  induction S using Finset.induction_on generalizing d with
  | empty =>
    apply diagonal_of_pos_entries
    intro i
    by_cases ij : i = j
    case neg => exact q i (by simp) ij

    subst i
    rw [det_diagonal, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)] at h
    apply pos_of_mul_pos_left h
    exact Finset.prod_nonneg fun i hi => (q i (by simp) (Finset.mem_erase.mp hi).1).le
  | @insert i S iS ih =>
    have ij : i ≠ j := fun e => jS (e ▸ Finset.mem_insert_self i S)
    have jS' : j ∉ S := fun h => jS (Finset.mem_insert_of_mem h)
    by_cases p : 0 < d i
    · exact ih jS' d h (fun k kS kj => if ki : k = i then ki ▸ p else
        q k (by simp [ki,kS]) kj)
    let f : ι → ℝ := fun k => if k = i ∨ k = j then -1 else 1
    have t := double_sign_flip i j ij
    have di : d i ≠ 0 := by
      rw [det_diagonal] at h
      exact Finset.prod_ne_zero_iff.mp h.ne' i (Finset.mem_univ i)
    have u := ih jS' (fun k => d k * f k)
      (by rw [← diagonal_mul_diagonal, det_mul]; exact mul_pos h t.det_pos)
      (fun k kS kj => by
        by_cases ki : k = i
        · subst k; simp [f]; exact lt_of_le_of_ne (le_of_not_gt p) di
        · simpa [f,ki,kj] using q k (by simp [ki,kS]) kj)
    have e : diagonal (fun k => d k * f k) * diagonal f = diagonal d := by
      rw [diagonal_mul_diagonal]
      congr
      funext k; unfold f; split <;> ring
    rw [← e]
    exact u.mul t

lemma diagonal_of_det_pos (d : ι → ℝ) (h : 0 < (diagonal d).det) :
    SmoothlyJoinedToOne (diagonal d) := by
  cases isEmpty_or_nonempty ι
  · exact diagonal_of_pos_entries d fun i => isEmptyElim i
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact diagonal_induction j (Finset.univ.erase j) (by simp) d h
    (fun k p q => (p (by simp [q])).elim)

theorem of_det_pos {A : Matrix ι ι ℝ} (h : 0 < A.det) : SmoothlyJoinedToOne A :=
  diagonal_transvection_induction SmoothlyJoinedToOne A (fun d e =>
    diagonal_of_det_pos d (e ▸ h)) (fun t => of_transvection _ _ t.hij t.c)
    (fun _ _ => mul)

end SmoothlyJoinedToOne

end

end OAI.Analysis.PositiveDeterminant

/-!
## Positive component of block-upper-triangular automorphisms

An endomorphism A of a finite-dimensional real vector space, preserving a specified linear
subspace W, is in the identity component of the group of such linear automorphisms as soon
as it has positive determinant both on W and on the whole space. Get smooth paths, rel W if
A is the identity there. For germ extensions.
-/

namespace OAI.Analysis.PositiveDeterminant

noncomputable section

open scoped ContDiff
open ContinuousLinearMap (fst inl inr snd)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]

theorem exists_smooth_path_of_det_pos {A : E →L[ℝ] E} (hA : 0 < A.det) :
    ∃ p : ℝ → E →L[ℝ] E, ContDiff ℝ ∞ p ∧ p 0 = .id _ _ ∧ p 1 = A ∧
      (∀ t, 0 < (p t).det) ∧ (A = .id _ _ → ∀ t, p t = .id _ _) := by
  classical
  by_cases h : A = .id _ _
  · exact ⟨fun _ => A, contDiff_const, h, rfl, fun _ => hA, fun _ _ => h⟩

  let B := Module.finBasis ℝ E
  let ι := Fin (Module.finrank ℝ E)
  let M := LinearMap.toMatrix B B A.toLinearMap
  have r : 0 < M.det := by unfold M; rw [LinearMap.det_toMatrix]; exact hA
  obtain ⟨p, g, i, f, u⟩ := SmoothlyJoinedToOne.of_det_pos r
  let K := LinearMap.toContinuousLinearMap.comp (Matrix.toLin B B).toLinearMap
  let L : (ι → ι → ℝ) →ₗ[ℝ] (E →L[ℝ] E) :=
    { toFun := K
      map_add' x y := K.map_add x y
      map_smul' c x := K.map_smul c x }
  refine ⟨fun t => K (p t), ?_, ?_, ?_, fun t => ?_, fun i => (h i).elim⟩
  · have P : ContDiff (F := ι → ι → ℝ) ℝ ∞ p :=
      contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => g a b
    exact (LinearMap.toContinuousLinearMap L).contDiff.comp P
  · dsimp only; rw [i]
    exact congrArg LinearMap.toContinuousLinearMap (Matrix.toLin_one B)
  · dsimp only; rw [f]
    exact congrArg LinearMap.toContinuousLinearMap ((Matrix.toLin B B).apply_symm_apply _)
  show 0 < LinearMap.det (Matrix.toLin B B (p t))
  rw [← LinearMap.det_toMatrix B,
    show LinearMap.toMatrix B B (Matrix.toLin B B (p t)) = _ from
      (LinearMap.toMatrix B B).apply_symm_apply (p t)]
  exact u t

end

end OAI.Analysis.PositiveDeterminant
