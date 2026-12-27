module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.EarlyReady.Early
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Ferry
import OAI.NumberTheory.BirchSwinnertonDyer.Restriction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Beacon
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Correction

/-!
# Finish sharp cutoff
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut

open BSDSpec.Abelian
open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

variable {K : Type} [Field K] [NumberField K] {A : Points K}
open Real

private lemma soften {η y : ℝ} (hp : 0 < η) (hy : 0 < y) :
    y * exp (-η*y) ≤ (2 / η^2) * y⁻¹ := by
  have k := Real.pow_div_factorial_le_exp (η*y) (by positivity) 2
  rw [neg_mul, Real.exp_neg]
  field_simp
  norm_num [Nat.factorial,mul_pow] at k
  ring_nf at k ⊢
  linarith

private lemma compensation_small (h : A.IsAV) :
    compensation A =O[atTop] fun y => y⁻¹ := by
  obtain ⟨η,hη,C,k⟩ := h.correction
  apply Asymptotics.IsBigO.of_bound (|C| * (2 / η^2))
  filter_upwards [eventually_ge_atTop 1] with y hy
  have yp := zero_lt_one.trans_le hy
  unfold compensation
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg yp.le,
    Real.norm_of_nonneg (show 0 ≤ y⁻¹ by positivity)]
  refine (mul_le_mul_of_nonneg_left (k y hy) yp.le).trans ?_
  rw [mul_left_comm, mul_assoc]
  exact mul_le_mul (le_abs_self _) (soften hη yp) (by positivity) (abs_nonneg _)

variable (st : Strong) (i : Independence)
include st i

lemma ready (h : A.IsAV) {m} (hm : Marks A.euler m) : EarlyReady A m 2 (A.res ℚ) := by
  have k := st K A h
  have j := i K A h
  obtain ⟨X⟩ := k.data
  have e := (j.euler _).mpr rfl
  have r := (weilRestriction ℚ K).res _ h
  have e' := ((i ℚ _ r).euler _).mpr rfl
  have b := beacon r e' ((res_marks h).mp hm)
  exact ⟨h, e, hm, b.left, marks_zero h e hm,
    j.B X ▸ k.positive X, j.B X ▸ k.formula X _ e,
    (compensation_small h).trans_tendsto tendsto_inv_atTop_zero,
    b.taut, r, e', restriction_L h⟩

private lemma exists_ready (h : A.IsAV) : ∃ m, EarlyReady A m 2 (A.res ℚ) := by
  obtain ⟨m,hm⟩ := (exists_marks h (((i K A h).euler _).mpr rfl)).exists
  exact ⟨m,ready st i h hm⟩

lemma sounded (h : A.IsAV) {m} (hm : Marks A.euler m) :
    ∃ C : ℝ,
      let F := fun y => step (A.res ℚ) y - A.rank * y + C
      Banker (ready st i h hm).shoal F ∧ (error A - F) =O[atTop] fun y => y⁻¹ := by
  obtain ⟨C,b,k⟩ := (ready st i h hm).precise
  have j : (fun y => (compensation A y).re) =O[atTop] fun y => y⁻¹ :=
    (Complex.reCLM.isBigO_comp _ _).trans (compensation_small h)
  exact ⟨C,b, by simpa [Pi.sub_def] using k.add j⟩

theorem launch : Sharp where
  probability := inferInstance
  setup h := by
    obtain ⟨_,v⟩ := exists_ready st i h
    exact ⟨EarlyReady.finite _, v.scale_pos, v.product_pos, v.markings⟩
  tail h := by
    obtain ⟨_,v⟩ := exists_ready st i h
    refine ⟨v.tail,v.tail.exception (fun y hy => ?_)⟩
    rw [error, mul_div_cancel_left₀ _ hy.ne', exp_log (v.ratio_pos hy)]
  one h _ hm := by
    have v := ready st i h hm
    exact ⟨v.phases,v.reads.samples⟩
  joint h _ hm s hs :=
    (reads_pi (fun j => (ready st i (h j) (hm j)).reads.shift (hs j))).samples

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut
