module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Abel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Spindrift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Strip


set_option autoImplicit false

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Reading

open BSDSpec Abelian BSDSpec.Sonar Windows Cut
open Real MeasureTheory Set

variable {K : Type} [Field K] [NumberField K] {A : Points K}
    {m : ℂ → ℝ} (h : Reading A m)

include h

/-! ## Smoothing -/

theorem smooth : SmoothSuccess A := by
  intro φ hf h0 h1 hmass
  have fc := hf.continuous
  have fc' := hf.continuous_deriv le_rfl
  obtain ⟨D, hD⟩ := isCompact_Icc (a := (0:ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    (fc.prodMk fc').continuousOn
  have D0 := (norm_nonneg _).trans (hD 0 (by simp))
  obtain ⟨C, hC, b⟩ := h.bounded
  refine ⟨2*C*D, fun a ℓ ha hℓ => ?_⟩
  have ap : 0 < a := by positivity
  have lp : 0 < ℓ := by positivity
  have le : a ≤ a+ℓ := by linarith
  let x (t : ℝ) := (t-a)/ℓ
  let w (t : ℝ) := φ (x t) * t
  let w' (t : ℝ) := deriv φ (x t) * (1/ℓ) * t + φ (x t)
  have d (t : ℝ) : HasDerivAt w (w' t) t := by
    simpa only [mul_one] using!
      (((hf.differentiable one_ne_zero).differentiableAt (x := x t)).hasDerivAt.comp t
        (((hasDerivAt_id' t).sub_const a).div_const ℓ)).mul (hasDerivAt_id' t)
  have c : Continuous w' := by unfold w' x; fun_prop
  have mass : (∫ t in a..a+ℓ, w t / t) = ℓ := by
    rw [intervalIntegral.integral_congr (g := fun t => φ ((t-a)/ℓ)) (by
      rw [uIcc_of_le le]
      intro t ht
      exact mul_div_cancel_right₀ _ (ap.trans_le ht.1).ne'),
      intervalIntegral.integral_comp_sub_right (fun t => φ (t/ℓ)),
      intervalIntegral.integral_comp_div _ lp.ne']
    simp [lp.ne', hmass]
  have val : smoothWindow A φ a ℓ - A.rank =
      -(∫ t in a..a+ℓ, error A t * (w' t / t))/ℓ := by
    have wa : w a = 0 := by simp [w, x, h0]
    have wb : w (a+ℓ) = 0 := by simp [w, x, lp.ne', h1]
    rw [show smoothWindow A φ a ℓ = (weighted A w (a+ℓ) - weighted A w a)/ℓ by
        simp only [smoothWindow, weighted_sub _ _ le, w, x, slot, weight, mul_comm],
      h.abel ap le (fun t _ => d t) c.continuousOn, mass, wa, wb]
    field_simp
    ring
  rw [val, abs_div, abs_neg, abs_of_pos lp, div_le_iff₀ lp]
  refine ((b _ _ ha le).2 _ (D*(1/ℓ + 1/a)) ?_).trans ?_
  · intro t ht
    have tp := ap.trans_le ht.1
    have p := hD (x t) ⟨div_nonneg (by linarith [ht.1]) lp.le,
      (div_le_one lp).mpr (by linarith [ht.2])⟩
    rw [Prod.norm_def, max_le_iff] at p
    unfold w'
    rw [add_div, mul_div_cancel_right₀ _ tp.ne']
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_of_nonneg (by positivity : 0 ≤ 1/ℓ),
      norm_div, norm_of_nonneg tp.le, mul_add, mul_one_div D a]
    gcongr
    · exact p.2
    · exact p.1
    · exact ht.1
  · rw [show 2*C*D*(1/ℓ+1/a) * ℓ = (2*ℓ)*C*(D*(1/ℓ+1/a)) by ring]
    gcongr; linarith

/-! ## Short averages -/

private theorem short_bound (g : Tail (error A)) :
    ∃ C : ℝ, ∀ y ℓ : ℝ, 1 ≤ y → 0 < ℓ → ℓ ≤ 1 →
      IntervalIntegrable (error A) volume y (y+ℓ) ∧
      (∫ t in y..y+ℓ, ‖error A t‖) ≤ ℓ * C * (1 + (log ℓ)^2) := by
  obtain ⟨c,D,c0,g⟩ := g
  obtain ⟨M,b⟩ := h.reads.tiles (p := 2) (by decide)
  refine ⟨(2/c)^2 + M^2 + |D|, fun y ℓ hy hℓ u => ?_⟩
  have le : y ≤ y+ℓ := by linarith
  let ν := strip y (y+ℓ)
  have : IsFiniteMeasure ν := by unfold ν strip; infer_instance
  have mass : ν.real univ = ℓ := by simp [ν, strip, measureReal_def, hℓ.le]
  have sub : ν ≤ tile y := Measure.restrict_mono (Ioc_subset_Ioc le_rfl (by linarith)) le_rfl
  have i := ((b y hy).one.mono_measure sub).int
  have m := (b y hy).mono_measure sub
  refine ⟨(strip_integrable le).mpr i, ?_⟩
  -- Split at V.
  let V := (-(2/c)*log ℓ)^2
  have V0 : 0 ≤ V := sq_nonneg _
  have v : exp (-c * √V) = ℓ^2 := by
    have lp := log_nonpos hℓ.le u
    rw [sqrt_sq (mul_nonneg_of_nonpos_of_nonpos (by simp; positivity) lp),
      show -c * (-(2/c)*log ℓ) = log ℓ + log ℓ by field_simp; ring,
      exp_add, exp_log hℓ, sq]
  let S := {t | V < ‖error A t‖}
  have s := measurableSet_lt measurable_const h.reads.left.norm (f := fun _ => V)
  have k : ν.real S ≤ |D| * ℓ^2 := by
    rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((sub S).trans ?_)
    rw [tile, Measure.restrict_apply s]
    refine le_trans (measure_mono ?_) ((g y V hy V0).trans ?_)
    · exact fun t ht => ⟨Ioc_subset_Icc_self ht.2, ht.1⟩
    · rw [v]
      exact ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self _)
  have it := m.imoment.const_mul ℓ
  have is := (integrable_const (μ := ν) (1/ℓ)).indicator s
  rw [strip_integral le]
  refine (integral_mono i.norm (((integrable_const V).add it).add is) ?_).trans ?_
  · intro t
    change ‖error A t‖ ≤ V + ℓ * ‖error A t‖^2 + S.indicator _ t
    by_cases ht : t ∈ S
    · rw [indicator_of_mem ht]
      field_simp
      nlinarith [sq_nonneg (ℓ * ‖error A t‖ - 1/2)]
    · rw [indicator_of_notMem ht, add_zero]
      exact (le_of_not_gt ht).trans (by simp; positivity)
  rw [integral_add' ((integrable_const V).add it) is,
    integral_add' (integrable_const V) it,
    integral_const, mass, integral_const_mul,
    integral_indicator s, setIntegral_const, smul_eq_mul, smul_eq_mul]
  refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left m.moment hℓ.le))
    (mul_le_mul_of_nonneg_right k (by positivity))).trans ?_
  unfold V
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem short (g : Tail (error A)) (s : 0 < scale A) :
    ShortAverage A := by
  obtain ⟨C, b⟩ := h.short_bound g
  refine ⟨C+A.rank, fun y ℓ hy hℓ u => ?_⟩
  obtain ⟨i, k⟩ := b y ℓ hy hℓ u
  have yp : 0 < y := by positivity
  have le : y ≤ y+ℓ := by linarith
  let M (t : ℝ) := log (scale A) + A.rank * log t
  have cont : ContinuousOn M (uIcc y (y+ℓ)) := by
    unfold M; rw [uIcc_of_le le]
    fun_prop (disch := exact fun _ ht => (yp.trans_le ht.1).ne')
  have formula (t) (ht : 0 < t) :
      log (product A t) = error A t / t + M t := by
    have p : 0 < scale A * t ^ A.rank := by positivity
    rw [normalized ht, show product A t = ratio A t * (scale A * t ^ A.rank) by
        exact (div_mul_cancel₀ _ p.ne').symm,
      log_mul (h.ratio_pos ht).ne' p.ne', log_mul s.ne' (by positivity), log_pow]
  have ip : IntervalIntegrable (fun t => log (product A t)) volume y (y+ℓ) :=
    ((h.integrable_normalized yp le).add cont.intervalIntegrable).congr (by
      rw [uIoc_of_le le]; exact fun t ht => (formula t (yp.trans ht.1)).symm)
  refine ⟨ip, ?_⟩
  rw [show avg (fun t => log (product A t)) y ℓ - M y =
      (∫ t in y..y+ℓ, log (product A t) - M y)/ℓ by
        rw [avg, intervalIntegral.integral_sub ip intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]; field_simp; ring,
    abs_div, abs_of_pos hℓ, div_le_iff₀ hℓ, ← Real.norm_eq_abs]
  have ix := i.norm.div_const y
  have idom : IntervalIntegrable (fun t => ‖error A t‖/y + (A.rank : ℝ)/y) volume y (y+ℓ) :=
    ix.add intervalIntegrable_const
  refine (intervalIntegral.norm_integral_le_of_norm_le le ?_ idom).trans ?_
  · refine .of_forall (fun t ht => ?_)
    have tp := yp.trans ht.1
    rw [formula t tp, add_sub_assoc]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_div, norm_of_nonneg tp.le]
      gcongr; exact ht.1.le
    · unfold M
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← log_div tp.ne' yp.ne',
        norm_of_nonneg (mul_nonneg (by positivity) (log_nonneg ((one_le_div yp).mpr ht.1.le))),
        ← mul_one_div]
      refine mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos (by positivity)).trans ?_) (by positivity)
      field_simp; linarith [ht.2]
  rw [intervalIntegral.integral_add ix intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div]
  refine (add_le_add (div_le_div_of_nonneg_right k yp.le) le_rfl).trans ?_
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Reading
