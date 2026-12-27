module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Sieve
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-!
# Split Mellin transform of G
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

open Complex Filter Topology Set

open MeasureTheory
open scoped Real

/-- Right here only the imaginary-axis values of G matter.
Package them (with the Fourier coefficients) at a fixed s. -/
structure Slice where
  s : ℂ
  pos : 0 < s.re
  lt : s.re < 1
  g : ℝ → ℂ
  a : ℕ → ℂ
  cont : ContinuousOn g (Ioi 0)
  rapid : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
    ‖g x - a 0‖ ≤ C * Real.exp (-x)
  fe (x : ℝ) (hx : 0 < x) :
    g x + dpow 1 x * g x⁻¹ = dpow s x + dpow (1-s) x
  has (x : ℝ) (hx : 0 < x) :
    HasSum (fun n : ℕ => a n * Real.exp (-π * n * x)) (g x)
  arcSum : ∃ A, ArcSum a A

namespace Slice

variable (d : Slice) {w : ℂ}

def e (x : ℝ) := d.g x - d.a 0

def b := sieve (completedRiemannZeta d.s / 2) d.a

/-- One of the two pieces in the split Mellin expression: the full one is obtained
by antisymmetrizing in w ↔ 1−w (and a normalization factor 2). -/
def R (w : ℂ) := high d.e (-(w/2)) / 2 + 1/(w-d.s) - d.a 0 / w

lemma cancel : ∃ C, Cancellation d.b C := by
  obtain ⟨_, h⟩ := d.arcSum
  exact ⟨_, h.cancel le_rfl⟩

lemma power (r : ℝ) : ∃ M, Power d.e M r := by
  obtain ⟨C, hC, H⟩ := d.rapid
  obtain ⟨n, hn⟩ := exists_nat_gt (-r)
  refine ⟨C * n.factorial, by positivity, ?_, fun x hx => ?_⟩
  · exact ((d.cont.mono (Ioi_subset_Ioi zero_le_one)).sub
      continuousOn_const).aestronglyMeasurable measurableSet_Ioi
  have xp := zero_lt_one.trans hx
  have he := Real.pow_div_factorial_le_exp x xp.le n
  rw [mul_assoc]
  apply (H x hx.le).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  grw [Real.exp_neg, ← he]
  rw [inv_div, div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_neg xp.le]
  gcongr <;> linarith

lemma analyticAt_high (w : ℂ) : AnalyticAt ℂ (high d.e) w := by
  obtain ⟨_, h⟩ := d.power (w.re-1)
  exact h.analyticAt_high (by linarith)

private lemma plus (u : ℂ) :
    HasMellin ((Ioi 1).indicator d.e) u (high d.e (-u)) := by
  obtain ⟨_, h⟩ := d.power (-u.re-1)
  exact h.has (by linarith)

private lemma elementary (hw : 1 < w.re) {z : ℂ} (hz : z.re ≤ 1) :
    HasMellin ((Ioc 0 1).indicator (dpow z)) (w/2) (2/(w-z)) := by
  rw [show 2/(w-z) = 1 / (w/2 + -(z/2)) by
    rw [← sub_eq_add_neg, ← sub_div, div_div_eq_mul_div]; ring]
  exact hasMellin_cpow_Ioc _ (by simp; linarith)

/-- Splitting at 1; the FE supplies the integrand on (0, 1). -/
lemma split (hw : 1 < w.re) :
    HasMellin d.e (w/2) (2 * (d.R w - d.R (1-w))) := by
  have low :=
    Mel.sub
      (Mel.add (elementary hw d.lt.le) (elementary hw (z := 1-d.s) (by simp; linarith [d.pos])))
      (Mel.scale (d.a 0) (Mel.add (elementary hw (z := 0) (by simp))
        (elementary hw (z := 1) (by simp))))
  have flip := Mel.shift (w := w/2) (-(1/2)) (Mel.inv (d.plus _))
  apply Mel.change (Mel.add (Mel.sub (d.plus _) flip) low)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, Measure.ae_ne _ (1:ℝ)] with t ht hn
    rcases lt_or_gt_of_ne hn with lt | gt
    · have lo : t ∈ Ioc 0 1 := ⟨ht, lt.le⟩
      have hi : t⁻¹ ∈ Ioi 1 := (one_lt_inv₀ ht).mpr lt
      have ne : t ∉ Ioi 1 := not_lt.mpr lt.le
      simp only [indicator_of_notMem ne, indicator_of_mem hi, indicator_of_mem lo,
        show dpow 0 t = 1 by simp [dpow], e]
      rw [← d.fe t ht]
      unfold dpow
      ring
    · have lo : t ∉ Ioc 0 1 := fun h => gt.not_ge h.2
      have hi : t⁻¹ ∉ Ioi 1 := fun h => gt.asymm ((one_lt_inv₀ ht).mp h)
      simp only [indicator_of_mem (mem_Ioi.mpr gt), indicator_of_notMem lo,
        indicator_of_notMem hi]; ring
  · unfold R
    rw [show 1 - w - d.s = -(w - (1 - d.s)) by ring, show 1-w = -(w-1) by ring,
      div_neg, div_neg]
    rw [show -(-(w-1) / 2) = - -(w/2 + -(1/2)) by ring]
    ring

private lemma far (hw : 6 < w.re) :
    Gammaℝ w * LSeries d.a (w/2) = 2 * (d.R w - d.R (1-w)) := by
  obtain ⟨_, ha⟩ := d.arcSum
  have hs := ha.summable (w := w/2) (by rw [div_ofNat_re]; linarith)
  have hr : 0 < (w/2).re := by rw [div_ofNat_re]; linarith
  have hn : w/2 ≠ 0 := ne_of_apply_ne re hr.ne'
  have k : HasSum (fun n : ℕ => (π:ℂ)^(-(w/2)) * Gamma (w/2) * d.a n /
      ofReal (n : ℝ) ^ (w/2)) (mellin d.e (w/2)) := by
    apply hasSum_mellin_pi_mul₀ (fun _ => by positivity) hr
    · intro t ht
      convert! (d.has t ht).sub (hasSum_ite_eq (0:ℕ) (d.a 0)) using 1
      ext1 n
      by_cases h : n=0 <;> simp [h]
    · have : Summable (LSeries.term d.a (w/2)) := hs
      refine this.norm.congr fun n => ?_
      rw [LSeries.norm_term_eq]
      by_cases h : n=0
      · rw [_root_.ite_eq_left h, h, Nat.cast_zero, Real.zero_rpow hr.ne', div_zero]
      · rw [_root_.ite_eq_right h]
  rw [← (d.split (by linarith : 1 < w.re)).2]
  have : HasSum _ _ := hs.LSeriesHasSum
  refine (this.mul_left _).unique ?_
  convert! k using 1
  ext1 n
  rw [LSeries.term_def, Gammaℝ_def, ofReal_natCast, neg_div]
  split_ifs with h
  · simp [h, zero_cpow hn]
  · rw [mul_div_assoc]

/-- Pole-cleared R. We multiply by w(w−1), as in Xi, leaving at most a
single pole (at s), then multiply also by w−s and include the constant ζ*(s). -/
def rod (w : ℂ) :=
  completedRiemannZeta d.s * (w-1) *
    (w + (w-d.s) * (w * high d.e (-(w/2)) * 2⁻¹ - d.a 0))

lemma rod_an (w : ℂ) : AnalyticAt ℂ d.rod w := by
  have g : AnalyticAt ℂ (fun z => high d.e (-(z/2))) w :=
    AnalyticAt.fun_comp (d.analyticAt_high _) (by fun_prop)
  unfold rod
  exact AnalyticAt.mul (by fun_prop)
    (analyticAt_id.add (AnalyticAt.mul (by fun_prop)
      (((analyticAt_id.mul g).mul analyticAt_const).sub analyticAt_const)))

lemma rod_s : d.rod d.s = Xi d.s := by
  rw [Xi_eq (ne_of_apply_ne re d.pos.ne') (ne_of_apply_ne re d.lt.ne), rod, sub_self]
  ring

private lemma rod_R (hw : w ≠ 0) (hs : w - d.s ≠ 0) :
    d.rod w / (w - d.s) =
      completedRiemannZeta d.s * w * (w-1) * d.R w := by
  unfold rod R
  field_simp
  ring

lemma right (hw : 1 < w.re) : w - d.s ≠ 0 :=
  sub_ne_zero.mpr (ne_of_apply_ne re (d.lt.trans hw).ne')

lemma left (hw : 1 < w.re) : 1-w - d.s ≠ 0 :=
  sub_ne_zero.mpr (ne_of_apply_ne re (by simp; linarith [d.pos]))

/-- Identification of the continued series with the quotient of the
split Mellin amplitude by completed zeta, in form ready for contour
integration. -/
lemma identify (hw : 1 < w.re) :
    Xi w * series d.b w = d.rod w / (w-d.s) - d.rod (1-w) / (1-w-d.s) := by
  refine prolong (f := fun z => Xi z * series d.b z)
    (g := fun z => d.rod z / (z-d.s) - d.rod (1-z) / (1-z-d.s))
    (b := 6) ?_ ?_ ?_ hw
  · intro z hz
    obtain ⟨_, h⟩ := d.cancel
    exact (anaXi z).mul (h.analyticAt_series hz)
  · intro z hz
    apply AnalyticAt.sub
    · exact (d.rod_an _).div (by fun_prop) (d.right hz)
    · exact (AnalyticAt.fun_comp (d.rod_an _) (by fun_prop)).div (by fun_prop) (d.left hz)
  intro z hz
  have h : 1 < z.re := by linarith
  have p := zero_lt_one.trans h
  have h0 : z ≠ 0 := ne_of_apply_ne re p.ne'
  have h1 : z ≠ 1 := ne_of_apply_ne re h.ne'
  rw [d.rod_R h0 (d.right h), d.rod_R (sub_ne_zero.mpr (Ne.symm h1)) (d.left h),
    Xi_eq h0 h1, ← (eq_div_iff (Gammaℝ_ne_zero_of_re_pos p)).mp (riemannZeta_def_of_ne_zero h0)]
  obtain ⟨_, ha⟩ := d.arcSum
  unfold b
  linear_combination z * (z-1) * Gammaℝ z * ha.right (completedRiemannZeta d.s / 2) hz +
    (z * (z-1) * completedRiemannZeta d.s / 2) * d.far hz

end Slice
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS
