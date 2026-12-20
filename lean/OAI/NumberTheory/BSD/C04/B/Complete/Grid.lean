module

public import OAI.NumberTheory.BSD.C04.B.Complete.GridBound
public import OAI.NumberTheory.BSD.C04.AgeBound
public import OAI.NumberTheory.ShaFiniteness.Twist.Grid
import OAI.NumberTheory.BSD.C04.B.Complete.Contact
import OAI.NumberTheory.ShaFiniteness.Green.Height

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C04

open RankCircuits RankCircuits.EC Real Filter

private lemma half_log {n : ℕ} (hn : 2 ≤ n) : 1 / 2 ≤ Real.log n := by
  have := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at this
  exact le_trans (by linarith : 1 / 2 ≤ Real.log 2)
    (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

lemma rdLog_gridField_bound (E : Geo) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) [NeZero n], 2 ≤ n → rdLog (ShaFiniteness.gridField E n) ≤ D * log n := by
  classical
  have hf : {p | E.Good p}ᶜ.Finite := ShaFiniteness.cofinite_good E
  let S := hf.toFinset
  let x := ∑ p ∈ S, log p.val
  have hx : 0 ≤ x := Finset.sum_nonneg fun p _ =>
    Real.log_nonneg (by exact_mod_cast p.prop.one_lt.le)
  refine ⟨2 * x + 5, by positivity, fun n _ hn => ?_⟩

  refine (rdLog_gridField E S (by simp [S]) n).trans ?_
  change x + _ ≤ _
  nlinarith [half_log hn]

private lemma avg_le (I : Band) : I.avg ≤ 3 * I.lower :=
  I.avg_le_upper.trans <| by
    rw [← div_le_iff₀ I.lower_pos, ← I.exp_ell]
    exact (exp_le_exp.mpr (I.ell_le.trans (by norm_num))).trans exp_one_lt_three.le

private lemma term_le {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 2 ≤ n) {D : ℝ} (hD : 0 < D) :
    a / n ^ 2 * log (exp 1 * a / (a / n ^ 2)) ≤ (4 + D) * log n * (a / n ^ 2) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h : exp 1 * a / (a / n ^ 2) = exp 1 * n ^ 2 := by field_simp
  rw [mul_comm, h, log_mul (by positivity) (by positivity), log_exp, log_pow]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  push_cast
  nlinarith [half_log hn]


lemma ageBound_grid_le (E : Geo) (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ C ≤ K ∧
      ∀ (B : Box) (n : ℕ) [NeZero n], 2 ≤ n →
      ∀ {α : Type} [Fintype α] (a : α → ℝ), (∀ i, 0 < a i) →
      ∀ (P : α → Pt), (∀ i, P i ∈ grid n) →
      ageBound E C B.m B.band B.h (ShaFiniteness.gridField E n) a P (fun i => a i / n ^ 2)
        ≤ B.gridBound K n a := by
  obtain ⟨D, hD, hR⟩ := rdLog_gridField_bound E
  refine ⟨3 * (2 + C * (4 + D)), by positivity, by nlinarith,
    fun B n _ hn α _ a ha P hP => ?_⟩
  let y := ∑ i, a i / n ^ 2
  have hy : 0 ≤ y := Finset.sum_nonneg fun i _ => div_nonneg (ha i).le (sq_nonneg _)
  have hz := half_log hn
  have hz' : 0 < log n := by linarith
  have hℓ := B.band.ell_pos
  have hℓ' : B.band.ell ≤ 1 := B.band.ell_le.trans (by norm_num)
  have hdiv : 0 < B.h / B.band.ell := div_pos B.pos hℓ
  have hm : B.m ≤ 2 * log n * (B.h / B.band.ell + y) := by
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (by linarith))
    apply le_add_of_le_of_nonneg _ hy
    apply (le_div_iff₀ hℓ).mpr
    rw [Box.m, mul_assoc]
    exact mul_le_of_le_one_right B.pos.le ((mul_le_of_le_one_left hℓ.le hℓ').trans hℓ')

  have hfreq :
      B.h * (log (2 / B.band.ell) + rdLog (ShaFiniteness.gridField E n))
        ≤ (4 + D) * log n * (B.h / B.band.ell) := by
    rw [mul_div_assoc', mul_comm ((4 + D) * log n), mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((le_div_iff₀ hℓ).mpr ?_) B.pos.le
    have hlog := log_le_sub_one_of_pos (show 0 < 2 / B.band.ell by positivity)
    rw [le_sub_iff_add_le, le_div_iff₀ hℓ] at hlog
    have h := calc
      rdLog (ShaFiniteness.gridField E n) * B.band.ell ≤ D * log n * B.band.ell :=
        mul_le_mul_of_nonneg_right (hR n hn) hℓ.le
      _ ≤ D * log n := mul_le_of_le_one_right (by positivity) hℓ'
    linarith
  unfold ageBound Box.gridBound
  simp_rw [show ∀ i, ShaFiniteness.height E (P i) = 0 from fun i => ShaFiniteness.height_grid E (hP i), mul_zero]
  rw [Finset.sum_const_zero, add_zero]
  have hterms :
      (∑ i, a i / n ^ 2 * log (exp 1 * a i / (a i / n ^ 2))) ≤ (4 + D) * log n * y := by
    unfold y
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => term_le (ha i) hn hD
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add hm (mul_le_mul_of_nonneg_left (add_le_add hfreq hterms) hC))
    B.band.avg_pos.le) ?_
  refine le_trans (mul_le_mul_of_nonneg_right (avg_le _) (by positivity)) ?_
  unfold y
  apply le_of_eq
  ring

end OAI.NumberTheory.BSD.C04
