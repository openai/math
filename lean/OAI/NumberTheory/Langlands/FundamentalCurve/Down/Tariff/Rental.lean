module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Rent
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.LinearCombination

/-! Kernel estimates for rent. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open MeasureTheory
open scoped ENNReal

variable {L : Type} [Lattice L] [Ranked L]
  {a b c : L → ℝ} {U V Z : L}

namespace Tariff

variable (ha : Tariff a)

include ha

theorem win_cont (h : U ≤ V) : Continuous (win a U V) := by
  let K : NNReal := ⟨rk V - rk U, sub_nonneg.mpr (rk_mono h)⟩
  have bound (t s : ℝ) : win a U V t - win a U V s ≤ K * dist t s := by
    refine sub_le_iff_le_add.mpr (win_le h ?_)
    intro x l u
    have m : (rk x - rk U) * (s - t) ≤ K * dist t s :=
      mul_le_mul_of_nonneg_left (by rw [dist_comm, Real.dist_eq]; exact le_abs_self _)
        (sub_nonneg.mpr (rk_mono l)) |>.trans
        (mul_le_mul_of_nonneg_right (sub_le_sub_right (rk_mono u) _) dist_nonneg)
    have p := ha.le_win l u s
    rw [gain_eq] at p ⊢
    linear_combination p + m
  refine LipschitzWith.continuous (K := K) (lipschitzWith_iff_dist_le_mul.mpr fun t s => ?_)
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨bound _ _, by rw [dist_comm]; exact bound _ _⟩

theorem back_cont (h : U ≤ V) : Continuous (back a U V) := by
  unfold back
  refine (ha.win_cont h).sub ?_
  simp only [gain_eq]
  exact continuous_const.sub (continuous_id.mul continuous_const)

theorem kern_nn (h : U ≤ V) (t) : 0 ≤ kernel a U V t := by
  unfold kernel
  split
  · exact ha.zero_back h t
  · exact ha.zero_win h t

theorem kern_meas (h : U ≤ V) : Measurable (kernel a U V) :=
  .ite measurableSet_Iic (ha.back_cont h).measurable (ha.win_cont h).measurable

/-- Equality criterion using a continuous gap dominated by a renta excess. -/
theorem gap_zero (h : U ≤ V) (fin : rent a U V ≠ ∞)
    {m : ℝ → ℝ≥0∞} (mm : Measurable m)
    (bound : ∀ t, ENNReal.ofReal (kernel a U V t) ≤ m t)
    (rent_m : 2 * ∫⁻ t, m t ≤ rent a U V)
    {w : ℝ → ℝ} (cw : Continuous w)
    (sharp : ∀ t, ENNReal.ofReal (kernel a U V t) = m t → w t = win a U V t) :
    w = win a U V := by
  unfold rent at fin rent_m
  have p : (∫⁻ t, ENNReal.ofReal (kernel a U V t)) ≠ ∞ := by
    intro e
    rw [e, ENNReal.mul_top (by simp)] at fin
    exact fin rfl
  have eq := ae_eq_of_ae_le_of_lintegral_le (.of_forall bound) p mm.aemeasurable
    ((ENNReal.mul_le_mul_iff_right (by simp) (by simp)).mp rent_m)
  apply (cw.ae_eq_iff_eq volume (ha.win_cont h)).mp
  exact eq.mono fun t e => sharp t e

omit ha in
private theorem parts (a : L → ℝ) (U Z V) (t) :
    kernel a U Z t + kernel a Z V t - kernel a U V t =
      win a U Z t + win a Z V t - win a U V t := by
  unfold kernel back
  split
  · linear_combination -(gain_add a t U Z V)
  · rfl

theorem split_rent (l : U ≤ Z) (u : Z ≤ V) :
    rent a U V ≤ rent a U Z + rent a Z V ∧
    (rent a U V ≠ ∞ → rent a U Z + rent a Z V ≤ rent a U V → ∀ t,
      win a U V t = win a U Z t + win a Z V t) := by
  let m := fun t => ENNReal.ofReal (kernel a U Z t) + ENNReal.ofReal (kernel a Z V t)
  have m_eq (t) : m t = ENNReal.ofReal (kernel a U Z t + kernel a Z V t) :=
    (ENNReal.ofReal_add (ha.kern_nn l t) (ha.kern_nn u t)).symm
  have bound (t) : ENNReal.ofReal (kernel a U V t) ≤ m t := by
    rw [m_eq]
    apply ENNReal.ofReal_le_ofReal
    rw [← sub_nonneg, parts]
    exact sub_nonneg.mpr (ha.split l u t)
  have r_eq : rent a U Z + rent a Z V = 2 * ∫⁻ t, m t := by
    unfold m rent
    rw [lintegral_add_left (ha.kern_meas l).ennreal_ofReal, mul_add]
  rw [r_eq]
  refine ⟨mul_le_mul_right (lintegral_mono bound) 2, ?_⟩
  intro fin eq t
  have mm : Measurable m :=
    (ha.kern_meas l).ennreal_ofReal.add (ha.kern_meas u).ennreal_ofReal
  refine (congrFun (ha.gap_zero (l.trans u) fin mm bound eq
    ((ha.win_cont l).add (ha.win_cont u)) ?_) t).symm
  intro s hs
  rw [m_eq, ENNReal.ofReal_eq_ofReal_iff (ha.kern_nn (l.trans u) s)
    (add_nonneg (ha.kern_nn l s) (ha.kern_nn u s))] at hs
  exact sub_eq_zero.mp (by rw [Pi.add_apply, ← parts, hs, sub_self])

/-- Comparison through a strike dilation. -/
theorem scale_rent (hb : Tariff b) (h : U ≤ V) {r : ℝ} (hr : 0 < r)
    (bound : ∀ t, kernel a U V (r * t) ≤ r * kernel b U V t) :
    rent a U V ≤ ENNReal.ofReal r ^ 2 * rent b U V := by
  let R := ENNReal.ofReal r
  have e : R • Measure.map (fun t : ℝ => r * t) volume = volume := by
    simpa [abs_of_pos hr] using Real.smul_map_volume_mul_left hr.ne'
  have int : (∫⁻ t, ENNReal.ofReal (kernel a U V t)) ≤ R * (R *
      ∫⁻ t, ENNReal.ofReal (kernel b U V t)) := by
    nth_rw 1 [← e]
    rw [lintegral_smul_measure, lintegral_map (g := fun t => r * t) (ha.kern_meas h).ennreal_ofReal
      (measurable_const.mul measurable_id), smul_eq_mul]
    refine mul_le_mul_right ?_ _
    rw [← lintegral_const_mul R (hb.kern_meas h).ennreal_ofReal]
    apply lintegral_mono
    intro t
    dsimp only [R]
    rw [← ENNReal.ofReal_mul hr.le]
    exact ENNReal.ofReal_le_ofReal (bound t)
  unfold rent
  refine (mul_le_mul_right int 2).trans ?_
  unfold R
  exact le_of_eq (by rw [sq]; ac_rfl)

theorem wdec (h : U ≤ V) : Antitone (win a U V) := by
  intro s t st
  refine win_le h fun x l u => le_trans ?_ (ha.le_win l u s)
  rw [gain_eq, gain_eq]
  linear_combination mul_le_mul_of_nonneg_right st (sub_nonneg.mpr (rk_mono l))

theorem binc (h : U ≤ V) : Monotone (back a U V) := by
  intro s t st
  refine back_le h fun x l u => le_trans ?_ (ha.le_back l u t)
  rw [gain_eq, gain_eq]
  linear_combination mul_le_mul_of_nonneg_right st (sub_nonneg.mpr (rk_mono u))

theorem zero_rent (h : U ≤ V)
    (bot : ∀ x, U ≤ x → x ≤ V → a x ≤ a U)
    (top : a U ≤ a V) : rent a U V = 0 := by
  have w : win a U V 0 ≤ 0 := win_le h fun x l u => by
    rw [gain_eq, zero_mul, sub_zero]
    exact sub_nonpos.mpr (bot _ l u)
  have p : back a U V 0 ≤ 0 := by
    rw [back, gain_eq, zero_mul, sub_zero]
    exact sub_nonpos.mpr (w.trans (sub_nonneg.mpr top))
  have k (t) : ENNReal.ofReal (kernel a U V t) = 0 := by
    apply ENNReal.ofReal_of_nonpos
    unfold kernel
    split
    · exact (ha.binc h ‹_›).trans p
    · exact (ha.wdec h (le_of_not_ge ‹_›)).trans w
  simp [rent, k]

theorem finite_rent (h : U ≤ V)
    {s t : ℝ} (l : win a U V s ≤ 0) (r : back a U V t ≤ 0) :
    rent a U V ≠ ∞ := by
  let C := ENNReal.ofReal (max (win a U V 0) (back a U V 0))
  let I := Set.Icc (min t 0) (max s 0)
  have b (x : ℝ) : ENNReal.ofReal (kernel a U V x) ≤ I.indicator (fun _ => C) x := by
    by_cases hx : x ∈ I
    · rw [Set.indicator_of_mem hx]
      apply ENNReal.ofReal_le_ofReal
      unfold kernel
      split
      · exact le_max_of_le_right (ha.binc h ‹_›)
      · exact le_max_of_le_left (ha.wdec h (le_of_not_ge ‹_›))
    · rw [Set.indicator_of_notMem hx]
      refine le_of_eq (ENNReal.ofReal_of_nonpos ?_)
      unfold kernel
      split
      · refine (ha.binc h ?_).trans r
        exact le_of_not_ge fun tx =>
          hx ⟨min_le_of_left_le tx, le_max_of_le_right ‹_›⟩
      · refine (ha.wdec h ?_).trans l
        exact le_of_not_ge fun xs =>
          hx ⟨min_le_of_right_le (le_of_not_ge ‹_›), le_max_of_le_left xs⟩
  apply ENNReal.mul_ne_top (by simp)
  apply ne_top_of_le_ne_top _ (lintegral_mono b)
  rw [lintegral_indicator (show MeasurableSet I from measurableSet_Icc), setLIntegral_const]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_Icc_lt_top.ne

end Tariff

namespace Tariff

variable (ha : Tariff a) (h : U ≤ V)
private theorem mn {d t : ℝ} (h : 0 < d) : d * t ≤ 0 ↔ t ≤ 0 := by
  simpa using mul_le_mul_iff_right₀ (b := t) (c := 0) h

include ha h

theorem plus_bound (hb : Tariff b)
    (we : ∀ t, win b U V t = win a U V t)
    (eq : b V - b U = a V - a U)
    (hc : Tariff c) {r : ℝ} (hr : 0 ≤ r) (lin : ∀ x, c x = a x + r * b x) :
    rent c U V ≤ ENNReal.ofReal (1+r) ^ 2 * rent a U V := by
  have d : 0 < 1+r := add_pos_of_pos_of_nonneg zero_lt_one hr
  refine hc.scale_rent ha h d fun t => ?_
  have b_eq : back b U V t = back a U V t := by
    rw [back, back, we, gain_eq, gain_eq, eq]
  have gain_lin (x y) :
      gain c ((1+r)*t) x y = gain a t x y + r * gain b t x y := by
    rw [gain_eq, gain_eq, gain_eq, lin, lin]
    ring
  unfold kernel
  simp only [mn d]
  split
  · apply back_le h
    intro x l u
    rw [gain_lin, add_mul, one_mul]
    exact add_le_add (ha.le_back l u t)
      (mul_le_mul_of_nonneg_left ((hb.le_back l u t).trans_eq b_eq) hr)
  · apply win_le h
    intro x l u
    rw [gain_lin, add_mul, one_mul]
    exact add_le_add (ha.le_win l u t)
      (mul_le_mul_of_nonneg_left ((hb.le_win l u t).trans_eq (we t)) hr)

theorem minus_bound
    (n : ∀ x, a x + b x ≤ 0) (l : a U + b U = 0) (u : a V + b V = 0)
    (hc : Tariff c) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) (lin : ∀ x, c x = a x + r * b x) :
    rent c U V ≤ ENNReal.ofReal (1-r) ^ 2 * rent a U V := by
  have d : 0 < 1-r := sub_pos.mpr hr.2
  refine hc.scale_rent ha h d fun t => ?_
  have gain_bd (x y) (e : a x + b x = 0) :
      gain c ((1-r)*t) x y ≤ (1-r) * gain a t x y := by
    rw [gain_eq, gain_eq, lin, lin]
    have r0 := hr.1
    linear_combination r * n y - r * e
  unfold kernel
  simp only [mn d]
  split
  · exact back_le h fun x i j => (gain_bd _ _ u).trans
      (mul_le_mul_of_nonneg_left (ha.le_back i j t) d.le)
  · exact win_le h fun x i j => (gain_bd _ _ l).trans
      (mul_le_mul_of_nonneg_left (ha.le_win i j t) d.le)

end Tariff

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
