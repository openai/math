module

public import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.Detector
import OAI.NumberTheory.Transcendence.PeriodRelations.Orbit.SplitBasis

/-!
# Finding bounded solutions

Use PeriodRelations Orbit's triangular frame and Cramer's rule, like Triangular.index.
For an asymptotic rational height version see FlagInterpolation/CurveInduction.
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.MumfordTate

open Period Matrix OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open scoped Matrix.Norms.Elementwise

open OAI.NumberTheory.Transcendence.PeriodRelations.Orbit

variable {I J K : Type} [Fintype I] [Fintype J]

omit [Fintype I] in
lemma sel {P : Matrix I I ℤ} {V : Matrix I J ℤ} {t : Finset I}
    (h : ∀ i ∈ t, P.col i ∈ Set.range V.col) :
    ∃ R : Matrix J I ℤ, Box R 1 ∧ ∀ i ∈ t, ∀ x, (V * R) x i = P x i := by
  classical
  choose j e using h
  refine ⟨Matrix.of fun a i => if g : i ∈ t then if a = j i g then 1 else 0 else 0,
    ?_, fun i g x => ?_⟩
  · intro _ _
    dsimp
    split_ifs <;> simp
  · simpa [mul_apply, g] using congrFun (e i g) x

public abbrev colSpace (V : Matrix I J ℤ) : Submodule ℚ (I → ℚ) :=
  Submodule.span ℚ (Set.range (V.map Int.cast).col)

variable [Fintype K] {V : Matrix I J ℤ} {W : Matrix I K ℤ}

lemma space_mul {A B : Matrix I I ℤ}
    (h : colSpace W ≤ colSpace V) (e : A * V = B * V) :
    A * W = B * W := by
  let f := Int.castRingHom ℚ
  change Submodule.span _ (Set.range (W.map f).col) ≤
    Submodule.span _ (Set.range (V.map f).col) at h
  rw [← range_mulVecLin, ← range_mulVecLin] at h
  obtain ⟨C,hC⟩ := mat_range_lift h
  apply Matrix.map_injective (f := f) Int.cast_injective
  dsimp only
  rw [Matrix.map_mul, Matrix.map_mul, ← hC, ← Matrix.mul_assoc, ← Matrix.map_mul, e,
      Matrix.map_mul, Matrix.mul_assoc]

lemma cost {n q : ℕ} (le : n ≤ q) {H : ℝ} (h : 0 ≤ H) :
    let b := n.factorial * (⌊H⌋₊ + 1) ^ n
    (b : ℝ) ≤ allowance q H ∧ ((n * (1 * b) : ℕ) : ℝ) ≤ allowance q H := by
  let x : ℝ := 2 + q + H
  have nq : (n : ℝ) ≤ q := by exact_mod_cast le
  have lo : 1 ≤ x := by dsimp [x]; linarith
  have hi : (n : ℝ) ≤ x := by dsimp [x]; linarith
  rintro b
  have fac : (n.factorial : ℝ) ≤ (n : ℝ)^n := by exact_mod_cast Nat.factorial_le_pow _
  have small : (b : ℝ) ≤ x^(n+n) := by
    rw [pow_add]
    unfold b; push_cast
    refine mul_le_mul (fac.trans (by gcongr)) (pow_le_pow_left₀ (by positivity) ?_ n)
      (by positivity) (by unfold x; positivity)
    dsimp [x]; linarith [Nat.floor_le h]
  have deg : n+n+1 ≤ (q+2)^4 :=
    (show n+n+1 ≤ (q+2)^2 by nlinarith).trans (Nat.pow_le_pow_right (by omega) (by decide))
  refine ⟨small.trans (pow_le_pow_right₀ lo (by omega)), ?_⟩
  apply le_trans _ (pow_le_pow_right₀ lo deg)
  rw [pow_succ', one_mul, Nat.cast_mul]
  exact mul_le_mul hi small (by positivity) (lo.trans' zero_le_one)

lemma na_iff {x : ℤ} {n : ℕ} : x.natAbs ≤ n ↔ ‖x‖ ≤ n := by
  simpa [Int.norm_eq_abs] using (Nat.cast_le (α:=ℝ) (m:=x.natAbs) (n:=n)).symm

lemma box_iff {B} : Box V B ↔ ‖V‖ ≤ B := by
  rw [norm_le_iff (by positivity)]
  simp only [Box, na_iff]

public lemma fit (h : colSpace W ≤ colSpace V) {q : ℕ} (le : Fintype.card I ≤ q) :
    ∃ (A : Matrix J K ℤ) (m : ℤ), m ≠ 0 ∧ V * A = m • W ∧
      max ‖A‖ ‖m‖ ≤ allowance q (‖V‖ + ‖W‖) := by
  classical
  let H := ‖V‖ + ‖W‖
  let B := ⌊H⌋₊ + 1
  have b : H ≤ (B : ℝ) := by simpa [B] using (Nat.lt_floor_add_one H).le
  have v : Box V B := box_iff.mpr ((le_add_of_nonneg_right (norm_nonneg _)).trans b)
  have w : Box W B := box_iff.mpr ((le_add_of_nonneg_left (norm_nonneg _)).trans b)
  obtain ⟨t,P,ne,p,hc,e⟩ := Triangular.frame (Nat.succ_pos _) v
  obtain ⟨R,r,hR⟩ := sel hc
  refine ⟨R * (P.adjugate * W), P.det, ne, ?_, ?_⟩
  · have g : V * R * P.adjugate * V = P * P.adjugate * V := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc P]
      ext x j
      rw [mul_apply, mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ t
      · rw [hR _ hi]
      · have z : (P.adjugate * V) i j = 0 := e j i hi
        rw [z, mul_zero, mul_zero]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, space_mul h g, mul_adjugate,
        Matrix.smul_mul, Matrix.one_mul]
  · obtain ⟨d,f⟩ := cost le (show 0 ≤ H by unfold H; positivity)
    refine max_le ((box_iff.mp (r.mul ?_)).trans f) ((na_iff.mp p.det).trans d)
    intro i j
    change ((P.adjugate *ᵥ W.col j) i).natAbs ≤ _
    rw [← cramer_eq_adjugate_mulVec, cramer_apply]
    apply Box.det
    intro x y
    rw [updateCol_apply]
    split
    · exact w _ _
    · exact p _ _

end OAI.AlgebraicGeometry.ZilberPink.MumfordTate
