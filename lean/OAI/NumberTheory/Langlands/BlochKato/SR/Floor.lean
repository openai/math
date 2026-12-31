module

public import OAI.NumberTheory.Langlands.BlochKato.SR.TraceMeasure

/-!
# Surplus floor of an admissible sequence

The liminf is finite a.e.; compute an upper bound on its integral
and, assuming the pointwise bound, derive the sharp quadratic inequality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open _root_.MeasureTheory Filter
open scoped ENNReal Topology

variable {ι : Type} [DecidableEq ι] [Fintype ι] {R : Spectrum ι} {K : ℝ}
variable (z : ℕ → Shot R K)

/-- Extended-real surplus floor of an experiment. -/
def low (p : ℝ × ℝ) : ℝ≥0∞ :=
  liminf (fun n => ENNReal.ofReal ((z n).field p)) atTop

/-- Real value (junk where infinite). -/
def lowVal (p : ℝ × ℝ) : ℝ := (low z p).toReal

namespace Admiss

variable {z} {ρ i s r : ℝ}

lemma field_eq (h : Admiss ρ i atTop z) (hs : s < 0) (hr : r < 0) :
    ∀ᶠ n in atTop, (z n).field (s,r) = (z n).S s r := by
  filter_upwards [h.width.eventually (eventually_ge_atTop (-s)),
    h.width.eventually (eventually_ge_atTop (-r))] with n hn hn'
  exact Set.indicator_of_mem (show (s,r) ∈ squareB (z n).B from
    ⟨⟨neg_le.mp hn, hs.le⟩, ⟨neg_le.mp hn', hr.le⟩⟩) _

lemma hits (h : Admiss ρ i atTop z) (hs : s < 0) (hr : r < 0)
    (fin : low z (s,r) < ∞) {a : ℝ} (ha : lowVal z (s,r) < a) :
    ∃ᶠ n in atTop, (z n).S s r < a := by
  have hi := (ENNReal.lt_ofReal_iff_toReal_lt fin.ne).mpr ha
  rw [low] at hi
  apply ((frequently_lt_of_liminf_lt (h := hi)).and_eventually (h.field_eq hs hr)).mono
  rintro n ⟨hn, he⟩
  rw [he] at hn
  exact lt_of_not_ge (fun hge => hn.not_ge (ENNReal.ofReal_le_ofReal hge))

end Admiss

variable [Nonempty ι]

lemma Shot.measurable_field (y : Shot R K) : Measurable y.field :=
  y.continuous_S.measurable.indicator (compact_squareB _).measurableSet

lemma measurable_low : Measurable (low z) :=
  Measurable.liminf fun n => (z n).measurable_field.ennreal_ofReal

namespace Admiss

variable {z} {ρ i : ℝ}
variable (h : Admiss ρ i atTop z)
include h

lemma lintegral_low :
    (∫⁻ p, low z p ∂law2) ≤ ENNReal.ofReal (budget ρ i) := by
  have g : Tendsto ENNReal.ofReal (𝓝[>] (budget ρ i)) (𝓝 (ENNReal.ofReal (budget ρ i))) :=
    (ENNReal.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto g
  filter_upwards [self_mem_nhdsWithin] with a ha
  refine (lintegral_liminf_le (μ := law2)
    (fun n => (z n).measurable_field.ennreal_ofReal)).trans ?_
  refine liminf_le_of_frequently_le ?_
  refine ((h.energy a ha).mono fun n hn => ?_).frequently
  rw [← ofReal_integral_eq_lintegral_ofReal (z n).field_integrable
      (.of_forall (z n).field_nn), Shot.field_integral]
  exact ENNReal.ofReal_le_ofReal hn

lemma low_finite : ∀ᵐ p ∂law2, low z p < ∞ :=
  ae_lt_top (measurable_low z) ((h.lintegral_low.trans_lt ENNReal.ofReal_lt_top).ne)

lemma integrable_low : Integrable (lowVal z) law2 :=
  integrable_toReal_of_lintegral_ne_top (measurable_low z).aemeasurable
    (h.lintegral_low.trans_lt ENNReal.ofReal_lt_top).ne

lemma integral_low : (∫ p, lowVal z p ∂law2) ≤ budget ρ i := by
  unfold lowVal
  rw [integral_toReal (measurable_low z).aemeasurable h.low_finite]
  exact ENNReal.toReal_le_of_le_ofReal h.budget_nn h.lintegral_low

variable {b : ℝ} (pw : Pointwise R b) (hK : 0 < K)
include pw hK

omit [Nonempty ι] in
lemma profile_low {s r} (hs : s < 0) (hr : r < 0)
    (fin : low z (s,r) < ∞) :
    i^2 * profile s r ≤ 4 * b * lowVal z (s,r) := by
  refine ge_of_tendsto (((continuous_const.mul continuous_id).tendsto (lowVal z (s,r))).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (lowVal z (s,r))))) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact pw ρ i K hK z h s r hs hr a ((h.hits hs hr fin ha).mono fun _ => le_of_lt)

lemma sharp (hb : 0 ≤ b) : i^2 ≤ 4 * b * budget ρ i := by
  calc
    i^2 = ∫ p, i^2 * profile p.1 p.2 ∂law2 := by rw [integral_const_mul, profile_integral, mul_one]
    _ ≤ ∫ p, 4 * b * lowVal z p ∂law2 := by
      apply integral_mono_ae (profile_integrable.const_mul _) (h.integrable_low.const_mul _)
      filter_upwards [h.low_finite, law2_neg] with p fin hp
      exact h.profile_low pw hK hp.1 hp.2 fin
    _ ≤ _ := by rw [integral_const_mul]; gcongr; exact h.integral_low

lemma deficit (hb : 0 ≤ b) : (i-b)^2 ≤ b * (b-ρ) := by
  have g := h.sharp pw hK hb
  unfold budget at g
  linear_combination g

lemma claim (hb : 0 ≤ b) : ρ ≤ b := by
  have d := h.deficit pw hK hb
  rcases hb.eq_or_lt with e|e
  · subst b
    have hi : i = 0 := by simpa [sq_nonpos_iff] using d
    have g := h.budget_nn
    rw [budget, hi] at g
    linarith
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans d) e)

lemma exact_trace (hb : 0 ≤ b) (eq : b = ρ) : i = b := by
  have d := h.deficit pw hK hb
  rw [← eq, sub_self, mul_zero] at d
  nlinarith

end Admiss

theorem Traced.claim {ρ b : ℝ} (t : Traced R ρ) (pw : Pointwise R b) (hb : 0 ≤ b) : ρ ≤ b :=
  let ⟨_, _, _, hK, h⟩ := t
  h.claim pw hK hb


/-! ## Stability bound -/

/-- Integral distance to target profile. -/
def error (z : Shot R K) (v : ℝ) : ℝ :=
  ∫ p, |z.field p - v * profile p.1 p.2| ∂law2

namespace Admiss

variable {z} {ρ i b : ℝ} (h : Admiss ρ i atTop z)
  (pw : Pointwise R b) (hK : 0 < K) (hb : 0 < b)
include h pw hK hb

omit [Nonempty ι] in
theorem field_lower {p} (hs : p.1 < 0) (hr : p.2 < 0) :
    Lower atTop (fun n => (z n).field p) (i^2 / (4*b) * profile p.1 p.2) := by
  intro a ha
  by_contra! hn
  have often : ∃ᶠ n in atTop, (z n).S p.1 p.2 ≤ a :=
    (hn.and_eventually (h.field_eq hs hr)).mono fun n e => e.2.ge.trans e.1.le
  rw [div_mul_eq_mul_div, lt_div_iff₀' (by positivity)] at ha
  exact ha.not_ge (pw ρ i K hK z h p.1 p.2 hs hr a often)

theorem error_upper {a : ℝ} (ha : budget ρ i - i^2 / (4*b) < a) :
    ∀ᶠ n in atTop, error (z n) (i^2 / (4*b)) ≤ a := by
  let v := i^2 / (4*b)
  have vnn : 0 ≤ v := by unfold v; positivity
  let f (p : ℝ × ℝ) := v * profile p.1 p.2
  have hf : Integrable f law2 := profile_integrable.const_mul _
  have fi : (∫ p, f p ∂law2) = v := by
    unfold f
    rw [integral_const_mul, profile_integral, mul_one]
  let g (n : ℕ) (p : ℝ × ℝ) := max (f p - (z n).field p) 0
  have hg (n) : Integrable (g n) law2 :=
    (hf.sub (z n).field_integrable).sup (integrable_zero _ _ _)
  have small : Tendsto (fun n => ∫ p, g n p ∂law2) atTop (𝓝 0) := by
    suffices Tendsto (fun n => ∫ p, g n p ∂law2) atTop (𝓝 (∫ _p, (0:ℝ) ∂law2)) by simpa
    apply tendsto_integral_of_dominated_convergence f (fun n => (hg n).aestronglyMeasurable) hf
    · intro n
      refine .of_forall fun p => ?_
      rw [Real.norm_of_nonneg (show 0 ≤ g n p from le_max_right ..)]
      exact max_le (sub_le_self _ ((z n).field_nn p)) (mul_nonneg vnn (profile_pos ..).le)
    filter_upwards [law2_neg] with p hp
    apply tendsto_order.2
    refine ⟨fun _ h => .of_forall fun _ => h.trans_le (le_max_right ..), ?_⟩
    intro c hc
    filter_upwards [h.field_lower pw hK hb hp.1 hp.2 _ (sub_lt_self (f p) (half_pos hc))] with n hn
    exact max_lt (by linarith) hc
  have eq n : error (z n) v = (z n).energy - v + 2 * ∫ p, g n p ∂law2 := by
    calc
      _ = ∫ p, (z n).field p - f p + 2 * g n p ∂law2 := by
        apply integral_congr_ae
        refine .of_forall fun p => ?_
        change |(z n).field p - f p| = _
        dsimp only [g]
        rcases le_total ((z n).field p) (f p) with e|e
        · rw [abs_of_nonpos (sub_nonpos.mpr e), max_eq_left (sub_nonneg.mpr e)]
          ring
        · rw [abs_of_nonneg (sub_nonneg.mpr e), max_eq_right (sub_nonpos.mpr e)]
          ring
      _ = _ := by
        rw [integral_add _ ((hg n).const_mul _), integral_sub (z n).field_integrable hf,
          fi, integral_const_mul, Shot.field_integral]
        exact (z n).field_integrable.sub hf
  obtain ⟨a',ha',ha''⟩ := exists_between ha
  filter_upwards [h.energy _ (sub_lt_iff_lt_add.mp ha'),
    small.eventually (ge_mem_nhds (half_pos (sub_pos.mpr ha'')))] with n hn hn'
  change _ ≤ _ at hn'
  rw [eq]
  linear_combination hn + 2 * hn'

/-- Stability estimate, in eventual form rather than `limsup`. -/
theorem stability {d : ℝ} (hd : b - ρ < d) :
    ∀ᶠ n in atTop, 4 * error (z n) (i^2 / (4*b)) + (i-b)^2 / b ≤ d := by
  have ht : budget ρ i - i^2 / (4*b) = (b - ρ - (i-b)^2 / b) / 4 := by
    unfold budget
    field_simp
    ring
  have h' : budget ρ i - i^2 / (4*b) < (d - (i-b)^2 / b) / 4 := by rw [ht]; gcongr
  filter_upwards [h.error_upper pw hK hb h'] with n hn
  linarith

/-- Rigidity in the equality case. -/
theorem exact_profile (eq : b = ρ) : Tendsto (fun n => error (z n) (b/4)) atTop (𝓝 0) := by
  have hv : i^2 / (4*b) = b/4 := by
    rw [h.exact_trace pw hK hb.le eq]
    field_simp
  apply tendsto_order.2
  constructor
  · exact fun _ h => .of_forall fun _ => h.trans_le (integral_nonneg fun _ => abs_nonneg _)
  intro a ha
  filter_upwards [h.stability pw hK hb (show b - ρ < a by rwa [eq, sub_self])] with n hn
  rw [hv] at hn
  linarith [div_nonneg (sq_nonneg (i-b)) hb.le]

end Admiss
end OAI.NumberTheory.Langlands.BlochKato.SR
