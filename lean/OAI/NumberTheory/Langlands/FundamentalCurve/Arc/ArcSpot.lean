module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcTrial
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic

/-!
# Recovering point lengths from sector ranks

An abstract consequence of the window formula and continuity.
In particular, the estimate for shrinking sectors is independent
of the width used in computing those ranks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Arc

open Filter MeasureTheory
open scoped Ac Topology

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {T : NNReal → C}
variable {Ω : Type} {V : C → Type*} {I : Type*} {X : C}

/-- A constant date on a sector, zero elsewhere. -/
def spot (E : Set Ω) (s : ℝ) : Ω → ℝ := E.indicator fun _ => s

theorem spot_nonneg (E : Set Ω) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ spot E s :=
  fun _ => Set.indicator_nonneg (fun _ _ => hs) _

variable [MeasurableSpace Ω] {μ : Measure Ω} {E : Set Ω} {s : ℝ}

theorem spot_measurable (hE : MeasurableSet E) (s : ℝ) :
    Measurable (spot E s) :=
  measurable_const.indicator hE

theorem spot_earlier (hE : MeasurableSet E) {r : ℝ} (h₀ : 0 ≤ r) (hr : r ≤ s) :
    Earlier (spot E r) (spot E s) where
  nonneg := spot_nonneg E h₀
  measurable := spot_measurable hE _
  le := Set.indicator_mono (fun _ => hr)

theorem integral_spot (μ : Measure Ω) (hE : MeasurableSet E) (s : ℝ) :
    ∫ z, spot E s z ∂μ = μ.real E * s := by
  rw [spot, integral_indicator hE, setIntegral_const, smul_eq_mul]

theorem spot_endDate {w : NNReal} (hE : MeasurableSet E) (hf : μ E < ⊤)
    (hs : 0 ≤ s) (hw : μ.real E * s ≤ w) : EndDate μ w (spot E s) where
  nonneg := spot_nonneg E hs
  measurable := spot_measurable hE s
  integrable := (integrable_indicator_iff hE).mpr (integrableOn_const hf.ne)
  fits := (integral_spot μ hE s).trans_le hw

/-- Normalized sector rank (multiplier removed). -/
def count (j : Arc S T Ω) (w : NNReal) (E : Set Ω) (s : ℝ) (t : PPTrial V I X)
    (x : ∀ {Y}, V Y → S.pred Y) (c : I → ℝ) : ℝ :=
  (rk (j.trial w 0 (spot E s) t x (fun i => spot E (c i))) -
    rk (j.den w (spot E s) X)) / j.mult

variable {j : Arc S T Ω} {w : NNReal} {p : Ω → ℝ → WinRead S}
  (hp : ∀ᵐ z ∂μ, (p z 0).Good 0)
variable (t : PPTrial V I X) (x : ∀ {Y}, V Y → S.pred Y) (c : I → ℝ)
  (hc : ∀ i, c i ∈ Set.Icc 0 s)
include hp hc

theorem Shows.count_eq (h : j.Shows μ w (spot E s) p) (hE : MeasurableSet E) :
    IntegrableOn (fun z => (p z s).val t x c) E μ ∧
    j.count w E s t x c = ∫ z in E, (p z s).val t x c ∂μ := by
  obtain ⟨hi, hr⟩ := h.trial h.zero t x (fun i => spot E (c i)) (fun i =>
    ⟨spot_nonneg E (hc i).1, spot_earlier hE (hc i).1 (hc i).2⟩)
  simp only [Pi.zero_apply, sub_zero] at hi hr
  have he : (fun z => (p z (spot E s z)).val t x (fun i => spot E (c i) z)) =ᵐ[μ]
      E.indicator (fun z => (p z s).val t x c) := by
    filter_upwards [hp] with z hz
    by_cases he : z ∈ E
    · simp only [spot, Set.indicator_of_mem he]
    · simp only [spot, Set.indicator_of_notMem he]
      apply le_antisymm _ (WinRead.val_nonneg ..)
      simpa only [max_self, zero_mul] using hz.val_le t x (fun _ => 0)
  refine ⟨(integrable_indicator_iff hE).mp (hi.congr he), ?_⟩
  rw [count, hr, integral_congr_ae he, integral_indicator hE, add_sub_cancel_right]
  exact mul_div_cancel_left₀ _ h.mult_pos.ne'

/-- Recovery estimate using a sufficiently small sector
of positive finite measure. -/
theorem count_local [TopologicalSpace Ω] {z₀ : Ω} {H : Set Ω} (hH : ∀ᵐ z ∂μ, z ∈ H)
    (hcont : ContinuousWithinAt (fun z => (p z s).val t x c) H z₀)
    (j : Arc S T Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 z₀, ∀ (E : Set Ω) (w : NNReal), E ⊆ U → MeasurableSet E → 0 < μ.real E →
      j.Shows μ w (spot E s) p →
      |j.count w E s t x c / μ.real E - (p z₀ s).val t x c| ≤ ε := by
  obtain ⟨U, hU, hE⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (hcont (Metric.ball_mem_nhds _ hε))
  refine ⟨U, hU, ?_⟩
  intro E w hu he hm h
  have hf := (ENNReal.toReal_pos_iff.mp hm).2
  obtain ⟨hi, hr⟩ := h.count_eq hp t x c hc he
  rw [hr, div_sub' hm.ne', abs_div, abs_of_pos hm, div_le_iff₀ hm]
  rw [← smul_eq_mul, ← setIntegral_const,
    ← integral_sub hi (integrableOn_const hf.ne), ← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const_ae hf
  filter_upwards [ae_restrict_mem he, ae_restrict_of_ae hH] with z hz hz'
  rw [← dist_eq_norm]
  exact le_of_lt (hE ⟨hu hz,hz'⟩)

end OAI.NumberTheory.Langlands.FundamentalCurve.Arc
