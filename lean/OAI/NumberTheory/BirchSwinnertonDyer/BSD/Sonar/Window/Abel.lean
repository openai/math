module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Reads
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Ladder
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Strip
import OAI.NumberTheory.BirchSwinnertonDyer.Audio

/-!
# Windows by partial summation

The weighted identity `abel`, useful also for the individual-cutoff
trace formula. For weights t this gives the window formula (`window_eq`),
with small integral remainder by the local L¹ bound. Thus we can read
the window from the same phases as the sharp-product error.
-/

set_option autoImplicit false

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window

open BSDSpec Abelian BSDSpec.Sonar Windows Cut
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology

variable {K : Type} [Field K] [NumberField K]

/-- Some inputs from the sharp-product analysis. -/
structure Reading (A : Points K) (m : ℂ → ℝ) : Prop where
  ratio_pos : ∀ {y : ℝ}, 0 < y → 0 < ratio A y
  log_ratio : ∀ {y : ℝ}, 0 < y →
    log (ratio A y) =
      (∑ᶠ v : FinitePrime K, if (q v : ℝ) ≤ exp y then log (A.normalized v 1) else 0) -
      (log (scale A) + A.rank * log y)
  reads : Reads (error A) (Z m)

/-! ## The weighted sum -/

@[expose] def slot (v : FinitePrime K) : ℝ := log (q v)

theorem slot_le {v : FinitePrime K} {y : ℝ} :
    slot v ≤ y ↔ (q v : ℝ) ≤ exp y :=
  log_le_iff_le_exp (by exact_mod_cast (band K).q_pos v)

theorem slot_positive (v : FinitePrime K) :
    0 < slot v :=
  log_pos (by exact_mod_cast (band K).two_le v)

theorem slot_ladder (K : Type) [Field K] [NumberField K] : Ladder (slot (K := K)) :=
  ⟨slot_positive, fun y => ((band K).finite_q (exp y)).subset (fun _ => slot_le.mp)⟩

@[expose] def weight (A : Points K) (v : FinitePrime K) : ℝ :=
  log (A.normalized v 1)

@[expose] def weighted (A : Points K) (φ : ℝ → ℝ) : ℝ → ℝ :=
  front slot (fun v => weight A v * φ (slot v))

theorem weighted_sub (A : Points K) (φ : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    weighted A φ b - weighted A φ a =
    ∑ᶠ v : FinitePrime K, if exp a < q v ∧ (q v : ℝ) ≤ exp b
      then weight A v * φ (slot v) else 0 := by
  unfold weighted
  rw [(slot_ladder K).front_self, (slot_ladder K).front_top _ hab,
    finsum_eq_sum_of_support_subset _ (s := (slot_ladder K).top b), ← Finset.sum_sub_distrib]
  · refine Finset.sum_congr rfl fun v hv => ?_
    simp only [slot_le, slot_le.mp ((slot_ladder K).mem_top.mp hv), and_true, ← not_le]
    split_ifs <;> simp
  · intro v hv
    refine (slot_ladder K).mem_top.mpr (slot_le.mpr (by_contra fun h => hv ?_))
    exact _root_.ite_eq_right (fun k => h k.2)

namespace Reading

variable {A : Points K} {m : ℂ → ℝ} {φ φ' : ℝ → ℝ} {a b y : ℝ} (h : Reading A m)

private def mid (A : Points K) (y : ℝ) := log (scale A) + A.rank * log y

private theorem deriv_mid (hy : 0 < y) :
    HasDerivAt (mid A) (A.rank * y⁻¹) y :=
  ((hasDerivAt_log hy.ne').const_mul _).const_add _

theorem normalized (hy : 0 < y) : error A y / y = log (ratio A y) := by
  unfold error
  field_simp

include h

private theorem excess (hy : 0 < y) :
    log (ratio A y) = front slot (weight A) y - mid A y := by
  simp [h.log_ratio hy, front, weight, slot_le, mid]

theorem integrable_normalized (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => error A t / t) volume a b := by
  have p (t) (ht : t ∈ uIcc a b) : 0 < t := by
    rw [uIcc_of_le hab] at ht; exact ha.trans_le ht.1
  have c : ContinuousOn (mid A) (uIcc a b) := fun t ht =>
    (deriv_mid (p t ht)).continuousAt.continuousWithinAt
  refine (((slot_ladder K).int_front (weight A) hab).sub c.intervalIntegrable).congr ?_
  intro t ht
  have hp := p t (uIoc_subset_uIcc ht)
  exact ((normalized hp).trans (h.excess hp)).symm

theorem abel (ha : 0 < a) (hab : a ≤ b)
    (d : ∀ t ∈ uIcc a b, HasDerivAt φ (φ' t) t)
    (c : ContinuousOn φ' (uIcc a b)) :
    weighted A φ b - weighted A φ a =
    (A.rank : ℝ) * (∫ t in a..b, φ t / t)
      + log (ratio A b) * φ b - log (ratio A a) * φ a -
      ∫ t in a..b, error A t * (φ' t / t) := by
  have p (t) (ht : t ∈ uIcc a b) : 0 < t := by
    rw [uIcc_of_le hab] at ht; exact ha.trans_le ht.1
  have hm (t) (ht : t ∈ uIcc a b) : HasDerivAt (mid A) (A.rank * t⁻¹) t :=
    deriv_mid (p t ht)
  have hm' : ContinuousOn (fun t : ℝ => A.rank * t⁻¹) (uIcc a b) :=
    continuousOn_const.mul (continuousOn_id.inv₀ (fun t ht => (p t ht).ne'))
  have cm : ContinuousOn (mid A) (uIcc a b) := fun t ht =>
    (hm t ht).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_congr (f := fun t => error A t * (φ' t / t))
    (g := fun t => front slot (weight A) t * φ' t - mid A t * φ' t) (by
      intro t ht
      dsimp only
      rw [← sub_mul, ← h.excess (p t ht), ← normalized (p t ht)]
      ring)]
  rw [intervalIntegral.integral_sub (((slot_ladder K).int_front (weight A) hab).mul_continuousOn c)
      (cm.intervalIntegrable.mul_continuousOn c),
    (slot_ladder K).abel (weight A) hab d c,
    intervalIntegral.integral_mul_deriv_eq_deriv_mul hm d hm'.intervalIntegrable c.intervalIntegrable,
    h.excess ha, h.excess (ha.trans_le hab), ← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_congr (f := fun t => A.rank * (φ t / t))
      (g := fun t : ℝ => A.rank * t⁻¹ * φ t) (fun _ _ => by ring)]
  unfold weighted
  ring

/-- Convenient for controlling the last integral. -/
theorem bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : ℝ), 1 ≤ a → a ≤ b →
      IntervalIntegrable (error A) volume a b ∧
      ∀ (f : ℝ → ℝ) (M : ℝ), (∀ t ∈ Icc a b, ‖f t‖ ≤ M) →
        ‖∫ t in a..b, error A t * f t‖ ≤ (b-a+1)*C*M := by
  obtain ⟨C, hC⟩ := h.reads.tiles one_ne_zero
  refine ⟨C, (hC 1 le_rfl).nonneg, fun a b ha hab => ?_⟩
  have k := pays_tiles hab (fun c hc => hC c (ha.trans hc))
  have i := (strip_integrable hab).mpr k.int
  refine ⟨i, fun f M hf => le_trans ?_ (mul_le_mul_of_nonneg_right k.cost
    ((norm_nonneg _).trans (hf a ⟨le_rfl, hab⟩)))⟩
  rw [← strip_integral hab, ← intervalIntegral.integral_mul_const]
  exact intervalIntegral.norm_integral_le_of_norm_le hab (.of_forall (fun t ht => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hf t ⟨ht.1.le, ht.2⟩) (norm_nonneg _)))
    (i.norm.mul_const _)

/-! ## The sharp window -/

variable {ℓ : ℝ}

omit h in
private theorem as_difference (hl : 0 < ℓ) :
    window A ℓ y = weighted A id (y+ℓ) - weighted A id y := by
  rw [weighted_sub A id (by linarith), window]
  simp only [weight, slot, id_eq, mul_comm]

theorem window_eq (hl : 0 < ℓ) (hy : 0 < y) :
    IntervalIntegrable (fun t => error A t / t) volume y (y+ℓ) ∧
    window A ℓ y = A.rank * ℓ + error A (y+ℓ) - error A y -
      ∫ t in y..y+ℓ, error A t / t := by
  have hab : y ≤ y+ℓ := by linarith
  refine ⟨h.integrable_normalized hy hab, ?_⟩
  have one : (∫ t in y..y+ℓ, id t / t) = ℓ := by
    rw [intervalIntegral.integral_congr (g := fun _ => 1) (by
      rw [uIcc_of_le hab]; exact fun t ht => div_self (hy.trans_le ht.1).ne')]
    simp
  rw [as_difference hl,
    h.abel (φ := id) (φ' := fun _ => 1) hy hab (fun t _ => hasDerivAt_id _) continuousOn_const,
    one]
  simp only [error, id_eq, mul_one_div]
  ring

theorem window_asymptotic (hl : 0 < ℓ) :
    (fun y => window A ℓ y - (A.rank * ℓ + error A (y+ℓ) - error A y)) =O[atTop]
      (fun y : ℝ => 1 / y) := by
  obtain ⟨C, _, k⟩ := h.bounded
  refine isBigO_iff.mpr ⟨(ℓ+1)*C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with y hy
  have p : 0 < y := by positivity
  rw [(h.window_eq hl p).2, sub_sub_cancel_left, norm_neg]
  simp only [div_eq_mul_inv, one_mul]
  specialize k y (y+ℓ) hy (by linarith)
  rw [show ℓ+1 = y+ℓ-y+1 by ring]
  refine k.2 (fun t => t⁻¹) _ (fun t ht => ?_)
  rw [norm_inv, norm_inv, Real.norm_of_nonneg p.le,
    Real.norm_of_nonneg (p.trans_le ht.1).le]
  exact inv_anti₀ p ht.1

theorem reads_window (hl : 0 < ℓ) :
    Reads (window A ℓ) (windowLaw A m ℓ) := by
  have s := (reads_const (A.rank * ℓ)).add ((h.reads.shift hl.le).sub h.reads)
  have d : window A ℓ = _ := funext (fun _ => as_difference hl)
  refine s.perturb ?_ ?_ ?_
  · have w : Measurable (weighted A id) := (slot_ladder K).measurable_front _
    rw [d]
    exact (w.comp (measurable_id.add_const ℓ)).sub w
  · intro b
    have k : ∃ C, ∀ y ≤ b+ℓ, ‖weighted A id y‖ ≤ C :=
      (slot_ladder K).bounded_front _ _
    obtain ⟨C, hc⟩ := k
    refine ⟨C+C, fun y hy => ?_⟩
    rw [as_difference hl]
    exact (norm_sub_le _ _).trans (add_le_add (hc _ (by linarith [hy.2])) (hc _ (by linarith [hy.2])))
  · simp only [← add_sub_assoc]
    exact (h.window_asymptotic hl).trans_tendsto
      (tendsto_const_nhds.div_atTop tendsto_id)

/-! ## Criterion lemmas -/

omit h in
theorem transfer {f g : ℝ → ℂ} (e : Tendsto (fun y => f y - g y) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) ↔ Tendsto g atTop (𝓝 0) :=
  ⟨fun k => by simpa using k.sub e, fun k => by simpa using e.add k⟩

/-- Taking real logs in the historical product asymptotic. -/
theorem historical_iff :
    Historical A ↔ Tendsto (fun y => log (ratio A y)) atTop (𝓝 0) := by
  constructor
  · intro (k : Tendsto _ _ _)
    simpa using k.log one_ne_zero
  · intro k
    have l := (continuous_exp.tendsto 0).comp k
    rw [exp_zero] at l
    refine l.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy using exp_log (h.ratio_pos hy)

/-- Complex version. -/
theorem historical_iff_complex :
    Historical A ↔ Tendsto (fun y => (log (ratio A y) : ℂ)) atTop (𝓝 0) := by
  rw [h.historical_iff]
  constructor
  · intro k; simpa using k.ofReal
  · intro k; simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp k

/-- Replacing R by a function approximating it at each cutoff. -/
theorem historical_iff_small {f : ℝ → ℂ}
    (hf : Tendsto (fun y => (error A y : ℂ) - f y) atTop (𝓝 0)) :
    Historical A ↔ f =o[atTop] (fun y : ℝ => y) := by
  rw [h.historical_iff_complex, ← isLittleO_norm_right,
    show (fun y : ℝ => ‖y‖) = (fun y : ℝ => ‖(y : ℂ)‖) by simp, isLittleO_norm_right,
    isLittleO_iff_tendsto' (by
      filter_upwards [eventually_gt_atTop 0] with y hy using by simp [hy.ne'])]
  apply transfer
  have l := hf.mul (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
  rw [zero_mul] at l
  refine l.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  rw [← normalized hy, Complex.ofReal_div, Complex.ofReal_inv]; ring

end Reading

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window
