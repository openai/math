module
public import OAI.NumberTheory.BSD.C09.Quaternion.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
import OAI.NumberTheory.BSD.C09.Quaternion.Sums
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Hermitian tools for projected recovery

Two elementary ways to recover quaternion Hermitian forms:
* Ray derivatives adding over any rank-one presentation imply linearity.
* Access to trace-touching minorants with different probe listings implies
  agreement with the standard minorant everywhere.
-/

public section

set_option autoImplicit false

open Filter Topology Set
open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace

namespace OAI.NumberTheory.BSD.C10.Project

open QHerm

variable {I J : Type} [Fintype I] [Fintype J]

/-- Additive, homogeneous on the PSD cone implies given by an inner product there. -/
theorem dual_cone {f : QHerm I → ℝ}
    (ha : ∀ {A B}, 0 ≤ A → 0 ≤ B → f (A + B) = f A + f B)
    (hs : ∀ {r : ℝ} {A}, 0 ≤ r → 0 ≤ A → f (r • A) = r * f A) :
    ∃ Q, ∀ {A}, 0 ≤ A → f A = ⟪Q, A⟫ := by
  classical
  have decomp (A : QHerm I) : ∃ B C, 0 ≤ B ∧ 0 ≤ C ∧ A = B - C :=
    ⟨‖A‖ • 1, ‖A‖ • 1 - A, smul_nonneg (norm_nonneg _) zero_le_one,
      sub_nonneg.mpr (le_norm_smul A), by abel⟩
  choose p m hp hm h using decomp
  let L (A : QHerm I) := f (p A) - f (m A)
  have L_eq {A B C} (hb : 0 ≤ B) (hc : 0 ≤ C) (he : A = B - C) :
      L A = f B - f C := by
    unfold L
    rw [sub_eq_sub_iff_add_eq_add, ← ha (hp A) hc, ← ha hb (hm A),
      sub_eq_sub_iff_add_eq_add.mp ((h A).symm.trans he)]
  have Ladd (A B) : L (A + B) = L A + L B := by
    rw [L_eq (add_nonneg (hp A) (hp B)) (add_nonneg (hm A) (hm B)) ?_,
      ha (hp A) (hp B), ha (hm A) (hm B)]
    · unfold L; abel
    · rw [add_sub_add_comm, ← h, ← h]
  have Lsmul (r : ℝ) (A) : L (r • A) = r * L A := by
    rcases le_total 0 r with hr | hr
    · rw [L_eq (smul_nonneg hr (hp A)) (smul_nonneg hr (hm A)) ?_,
        hs hr (hp A), hs hr (hm A), ← mul_sub]
      rw [← smul_sub, ← h]
    · replace hr := neg_nonneg.mpr hr
      rw [L_eq (smul_nonneg hr (hm A)) (smul_nonneg hr (hp A)) ?_,
        hs hr (hm A), hs hr (hp A), ← mul_sub, neg_mul, ← mul_neg, neg_sub]
      rw [← smul_sub, neg_smul, ← smul_neg, neg_sub, ← h]
  let M : QHerm I →ₗ[ℝ] ℝ := ⟨⟨L, Ladd⟩, Lsmul⟩
  refine ⟨(InnerProductSpace.toDual ℝ _).symm M.toContinuousLinearMap, fun {A} hA => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  change f A = L A
  have : f 0 = 0 := by simpa using hs le_rfl le_rfl
  rw [L_eq hA le_rfl (sub_zero A).symm, this, sub_zero]

/-- If directional derivatives add on all rank-one presentations, they are linear. -/
theorem ray_tangent {f : QHerm I → ℝ} {h : QCol I → ℝ}
    (hx : ∀ {J : Type} [Fintype J] (x : J → QCol I),
      HasDerivWithinAt (fun t : ℝ => f (t • ∑ j, rankOne (x j)))
        (∑ j, h (x j)) (Ici 0) 0) :
    ∃ Q : QHerm I, (∀ v, Q.eval v = h v) ∧
      ∀ {A}, 0 ≤ A →
        HasDerivWithinAt (fun t : ℝ => f (t • A)) ⟪Q, A⟫ (Ici 0) 0 := by
  let d (A : QHerm I) := derivWithin (fun t : ℝ => f (t • A)) (Ici 0) 0
  have dx {J : Type} [Fintype J] (x : J → QCol I) :
      d (∑ j, rankOne (x j)) = ∑ j, h (x j) :=
    (hx x).derivWithin (uniqueDiffWithinAt_Ici _)
  have dd {A : QHerm I} (ha : 0 ≤ A) :
      HasDerivWithinAt (fun t : ℝ => f (t • A)) (d A) (Ici 0) 0 := by
    obtain ⟨x, rfl⟩ := exists_sum_rankOne ha
    rw [dx x]
    exact hx x
  have da {A B : QHerm I} (ha : 0 ≤ A) (hb : 0 ≤ B) : d (A + B) = d A + d B := by
    obtain ⟨x, rfl⟩ := exists_sum_rankOne ha
    obtain ⟨y, rfl⟩ := exists_sum_rankOne hb
    rw [dx x, dx y]
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using dx (Sum.elim x y)
  have ds {r : ℝ} {A : QHerm I} (hr : 0 ≤ r) (ha : 0 ≤ A) : d (r • A) = r * d A := by
    have hd : HasDerivWithinAt (fun t => t * r) r (Ici 0) 0 := by
      simpa using ((hasDerivAt_id' 0).mul_const r).hasDerivWithinAt (s := Ici 0)
    have hd' : HasDerivWithinAt (fun t : ℝ => f (t • r • A)) (r * d A) (Ici 0) 0 := by
      simpa only [smul_eq_mul, Function.comp_def, mul_smul] using
        (dd ha).scomp_of_eq 0 hd (fun _ hx => mul_nonneg hx hr) (zero_mul _).symm
    exact hd'.derivWithin (uniqueDiffWithinAt_Ici _)
  obtain ⟨Q, hQ⟩ := dual_cone da ds
  refine ⟨Q, ?_, ?_⟩
  · intro v
    rw [← inner_rankOne, ← hQ (rankOne_nonneg v)]
    simpa using dx (fun _ : Unit => v)
  · intro A ha
    rw [← hQ ha]
    exact dd ha

omit [Fintype I] in
/-- Gram product as sum over columns. -/
theorem gram_sum [DecidableEq J] (Y : Matrix I J ℍ) :
    cong 1 Y = ∑ j, rankOne (Y * QCol.e j) := by
  refine QHerm.ext (Matrix.ext fun i k => ?_)
  simp only [cong_m, one_m, Matrix.mul_one, sum_m, Matrix.sum_apply, rankOne_apply,
    QCol.mul_e_apply]
  rw [Matrix.mul_apply]
  rfl

omit [Fintype I] in
/-- Pack an arbitrary finite list as a probe matrix. -/
theorem as_probe_matrix [DecidableEq J] (x : J → QCol I) :
    ∃ Y : Matrix I J ℍ, (∀ j, Y * QCol.e j = x j) ∧
      cong 1 Y = ∑ j, rankOne (x j) := by
  let Y : Matrix I J ℍ := Matrix.of fun i j => x j i ()
  have h (j) : Y * QCol.e j = x j := Matrix.ext fun i _ => QCol.mul_e_apply _ _ _ _
  exact ⟨Y, h, by rw [gram_sum]; simp_rw [h]⟩

variable [DecidableEq I] [DecidableEq J]

private theorem frame (x : QCol I) :
    ∃ (r : ℝ) (Y : Matrix I (Unit ⊕ I) ℍ),
      0 < r ∧ cong 1 Y = r • 1 ∧ Y * QCol.e (.inl ()) = x := by
  let r := ‖rankOne x‖ + 1
  have hl : rankOne x ≤ r • 1 :=
    (le_norm_smul _).trans (smul_le_smul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      zero_le_one)
  obtain ⟨z, hz⟩ := exists_sum_rankOne (sub_nonneg.mpr hl)
  obtain ⟨Y, y, eq⟩ := as_probe_matrix (Sum.elim (fun _ : Unit => x) z)
  refine ⟨r, Y, by unfold r; positivity, ?_, y (.inl ())⟩
  rw [eq, Fintype.sum_sum_type, Fintype.sum_unique]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← hz]
  abel

private theorem frame_le {Y : Matrix I J ℍ} {r : ℝ} (hr : 0 < r)
    (h : Y * Yᴴ = r • 1) :
    cong 1 Yᴴ ≤ r • 1 := by
  let G := cong 1 Yᴴ
  have gg : G.m * G.m = r • G.m := by
    unfold G
    rw [cong_m, one_m, Matrix.mul_one, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc Y, h]
    simp
  let H : QHerm J := r • 1 - G
  have hh : cong 1 H.m = r • H := by
    refine QHerm.ext ?_
    rw [cong_m, one_m, Matrix.mul_one, herm, smul_m]
    unfold H
    rw [sub_m, smul_m, one_m, Matrix.sub_mul, Matrix.mul_sub G.m, gg]
    simp
  rw [← sub_nonneg]
  have : 0 ≤ r • H := hh ▸ cong_nonneg zero_le_one H.m
  simpa only [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using
    smul_nonneg (inv_nonneg.mpr hr.le) this

private theorem frame_trace {Y : Matrix I J ℍ} {r : ℝ} (hr : 0 < r)
    (hY : cong 1 Y = r • 1) {h : QCol I → ℝ}
    {P : QHerm J} (hp : P ≤ 0) (he : ∀ v, P.eval v ≤ h (Y * v)) :
    P.trace ≤ r * ∑ i, h (QCol.e i) := by
  have hYY : Y * Yᴴ = r • 1 := by simpa using congrArg QHerm.m hY
  apply le_of_mul_le_mul_left _ hr
  calc
    r * P.trace = ⟪P, r • 1⟫ := by rw [real_inner_smul_right, inner_one]
    _ ≤ ⟪P, cong 1 Yᴴ⟫ := by
      simpa only [inner_neg_left, neg_le_neg_iff] using
        inner_le_right (neg_nonneg.mpr hp) (frame_le hr hYY)
    _ = ∑ i, P.eval (Yᴴ * QCol.e i) := by
      rw [gram_sum, inner_sum]; simp_rw [inner_rankOne]
    _ ≤ r * (r * ∑ i, h (QCol.e i)) := by
      rw [← mul_assoc, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      have H := he (r⁻¹ • (Yᴴ * QCol.e i))
      rw [eval_smul_vec, Matrix.mul_smul, ← Matrix.mul_assoc, hYY, Matrix.smul_mul,
        Matrix.one_mul, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at H
      rw [inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hr), pow_two] at H
      exact H

/-- Recovery by comparing trace-touching minorants using different probe lists.

Only the second list length `1 + card I` is needed. No prior homogeneity
of `h` is required: we compare frames at arbitrary scale. -/
theorem eq_minorant {h : QCol I → ℝ} {Q : QHerm I}
    (hq : ∀ x, Q.eval x ≤ h x) (ht : ∑ i, h (QCol.e i) ≤ Q.trace)
    (recover : ∀ Y : Matrix I (Unit ⊕ I) ℍ, ∃ P : QHerm (Unit ⊕ I), P ≤ 0 ∧
      (∀ v, P.eval v ≤ h (Y * v)) ∧ ∑ j, h (Y * QCol.e j) ≤ P.trace)
    (x : QCol I) : Q.eval x = h x := by
  obtain ⟨r, Y, hr, hY, hx⟩ := frame x
  obtain ⟨P, hp, he, hpt⟩ := recover Y
  have hle : ∑ j, h (Y * QCol.e j) ≤ ∑ j, Q.eval (Y * QCol.e j) := calc
    _ ≤ r * Q.trace := hpt.trans ((frame_trace hr hY hp he).trans
      (mul_le_mul_of_nonneg_left ht hr.le))
    _ = _ := by rw [← inner_one, ← real_inner_smul_right, ← hY, gram_sum, inner_sum]; simp
  rw [← hx]
  exact (Finset.sum_eq_sum_iff_of_le (fun j (_ : j ∈ Finset.univ) =>
      hq (Y * QCol.e j))).mp ((Finset.sum_le_sum (fun _ _ => hq _)).antisymm hle) _
      (Finset.mem_univ _)

end OAI.NumberTheory.BSD.C10.Project
