module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Mass
public import OAI.NumberTheory.Langlands.PartialTrim
public import OAI.NumberTheory.Langlands.Meter.Read
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Central label representation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open MeasureTheory Set

variable {L : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
  {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- A central meter realizing a modular cost by integration on every subobject. -/
structure Duplex (m : Meter L S) (f : S → ℝ) (b : L → ℝ) : Prop where
  split (x) : m.Splits x
  meas : Measurable f
  integrable : Integrable f m.measure
  eq (x) : b x = ∫ s, f s ∂(m.toPMeter.restrict x).measure

/-- Central label existence interface. -/
class MassTheory : Prop where
  meter {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] [MetricSpace L] [RankMetric L]
    {b : L → ℝ} (h : Mass b) : ∃ m : Meter L ℝ, Duplex m id b

variable {m : Meter L S} {n : Meter L T} {b c : L → ℝ} {f g : S → ℝ}

namespace Duplex

variable (h : Duplex m f b)
include h

theorem split' (x) : m.toPMeter.Splits x := h.split x

theorem int (x) : Integrable f (m.toPMeter.restrict x).measure :=
  h.integrable.mono_measure (PMeter.measure_le (h.split' x).restrict_le)

theorem due {E} (he : MeasurableSet E) : b (m.cell E) = ∫ s in E, f s ∂m.measure := by
  rw [h.eq]
  change (∫ s, f s ∂(m.toPMeter.restrict (m.toPMeter.cell E)).measure) = _
  rw [PMeter.measure_restrict_cell _ he, Meter.measure_toPMeter]

theorem add (k : Duplex m g c) : Duplex m (f + g) (b + c) where
  split := h.split
  meas := h.meas.add k.meas
  integrable := h.integrable.add k.integrable
  eq x := by
    rw [Pi.add_apply, h.eq, k.eq, ← integral_add (h.int _) (k.int _)]
    rfl

theorem neg : Duplex m (-f) (-b) where
  split := h.split
  meas := h.meas.neg
  integrable := h.integrable.neg
  eq x := by rw [Pi.neg_apply, h.eq, ← integral_neg]; rfl

theorem sub (k : Duplex m g c) : Duplex m (f - g) (b - c) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add k.neg

theorem mulConst (t : ℝ) : Duplex m (fun s => f s * t) (fun x => b x * t) where
  split := h.split
  meas := h.meas.mul_const _
  integrable := h.integrable.mul_const _
  eq x := by rw [integral_mul_const, h.eq]

theorem smul (t : ℝ) : Duplex m (t • f) (t • b) where
  split := h.split
  meas := measurable_const.mul h.meas
  integrable := h.integrable.const_mul _
  eq x := by simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, h.eq]

theorem pull {p : T → S} (hn : ∀ x, n.Splits x) (e : n.Read m p) :
    Duplex n (f ∘ p) b where
  split := hn
  meas := h.meas.comp e.measurable
  integrable := by
    have i := h.integrable
    rw [e.measure_eq] at i
    exact i.comp_measurable e.measurable
  eq x := by
    have hs : n.toPMeter.Splits x := hn x
    rw [h.eq, ← e.map_eq, Meter.toPMeter_map, hs.restrict_map, PMeter.measure_map,
      integral_map e.measurable.aemeasurable h.meas.aestronglyMeasurable]
    rfl

private theorem integral_tilt (t : ℝ) (x : L) :
    (∫ s, (f s - t) ∂(m.toPMeter.restrict x).measure) =
      b x - t * (rk x - rk (⊥ : L)) := by
  rw [integral_sub (h.int x) (integrable_const t), ← h.eq, integral_const,
    PMeter.measureReal_apply _ MeasurableSet.univ, PMeter.cell_univ,
    (h.split' x).carrier_restrict, smul_eq_mul, mul_comm]

theorem dom_all {a c : L} (h' : a ≤ c) (t) :
    win b a c t ≤
      (∫ s, max (f s - t) 0 ∂(m.toPMeter.restrict c).measure) -
       ∫ s, max (f s - t) 0 ∂(m.toPMeter.restrict a).measure := by
  let μ := fun x => (m.toPMeter.restrict x).measure
  let p := fun s => max (f s - t) 0
  let r := fun s => f s - t
  have rp (s) : r s ≤ p s := le_max_left ..
  have mon : Monotone μ :=
    fun _ _ hle => PMeter.measure_le ((h.split' _).restrict_mono (h.split' _) hle)
  have ri (x) : Integrable r (μ x) := (h.int x).sub (integrable_const _)
  have pi (x) : Integrable p (μ x) := (ri x).pos_part
  apply win_le h' _
  intro x l u
  change _ ≤ (∫ s, p s ∂μ c) - ∫ s, p s ∂μ a
  apply le_trans (b := (∫ s, p s ∂μ x) - ∫ s, p s ∂μ a)
  · have hax := integral_mono_measure (mon l)
      (Filter.Eventually.of_forall fun s => sub_nonneg.mpr (rp s)) ((pi x).sub (ri x))
    rw [integral_sub (pi a) (ri a), integral_sub (pi x) (ri x)] at hax
    simp only [μ, r, h.integral_tilt] at hax ⊢
    rw [gain_eq]
    linarith
  · exact sub_le_sub_right (integral_mono_measure (mon u)
      (Filter.Eventually.of_forall fun _ => le_max_right ..) (pi c)) _

theorem dom {E F} (he : MeasurableSet E) (hf : MeasurableSet F) (hef : E ⊆ F) (t) :
    win b (m.cell E) (m.cell F) t ≤ ∫ s in F \ E, max (f s - t) 0 ∂m.measure := by
  have i : Integrable (fun s => max (f s - t) 0) m.measure :=
    (h.integrable.sub (integrable_const _)).pos_part
  rw [setIntegral_sdiff he i.integrableOn hef, ← Meter.measure_toPMeter,
    ← PMeter.measure_restrict_cell _ he, ← PMeter.measure_restrict_cell _ hf]
  exact h.dom_all (m.cell_mono he hf hef) t

end Duplex

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
