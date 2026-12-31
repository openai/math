module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation

/-!
# Evaluation probability covering

For local directed prices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open MeasureTheory

variable {R : Arith}

/-- Compact Radon probability space over the evaluations. -/
structure World (v : R.Place) where
  sample : Type
  [top : TopologicalSpace sample]
  [meas : MeasurableSpace sample]
  [borel : BorelSpace sample]
  [compact : CompactSpace sample]
  [t2 : T2Space sample]
  law : Measure sample
  [prob : IsProbabilityMeasure law]
  [regular : law.Regular]
  [pos : law.IsOpenPosMeasure]
  eval : sample → v.Eval
  continuous_eval : Continuous eval
  map_eval : Measure.map eval law = v.law

namespace World

variable {v : R.Place}

instance : CoeSort (World v) Type := ⟨sample⟩

attribute [instance] top meas borel compact t2 prob regular pos

instance (w : World v) : Nonempty w := Measure.nonempty_of_neZero w.law

end World


open scoped NNReal

/-- A finite selection of measured places and possibly generic bonus. -/
structure Tour (W : Set R.Place) (ι : Type) [Fintype ι] where
  spot : ι → W
  inj : Function.Injective spot
  bonus : ℝ
  bonus_nonneg : 0 ≤ bonus
  positive : 0 < bonus + ∑ i, (spot i).val.weight

namespace Tour

variable {W : Set R.Place} {ι : Type} [Fintype ι] (t : Tour W ι)

def wt (i : ι) : ℝ := (t.spot i).val.weight

theorem wt_pos (i : ι) : 0 < t.wt i := (t.spot i).val.weight_pos

def total : ℝ := t.bonus + ∑ i, t.wt i

theorem total_pos : 0 < t.total := t.positive

def color : ℝ≥0 := ⟨t.total⁻¹, inv_nonneg.2 t.total_pos.le⟩

@[simp] theorem coe_color : (t.color : ℝ) = t.total⁻¹ := rfl

end Tour

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
