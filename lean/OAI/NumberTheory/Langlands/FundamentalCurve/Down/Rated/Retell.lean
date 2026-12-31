module

import Mathlib.MeasureTheory.Integral.Bochner.Set
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Rated

/-! Push score bounds through a measurable relabeling. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open MeasureTheory Set

variable {L Ω Ψ : Type} [Lattice L] [Ranked L] [MeasurableSpace Ω] [MeasurableSpace Ψ]

lemma Rated.map {μ : Measure Ω} {c : Set Ω → L} {d : Set Ψ → L}
    {a : L → ℝ} {s : Ω → ℝ} (h : Rated μ c a s)
    {f : Ω → Ψ} (hf : Measurable f)
    {r : Ψ → ℝ} (hr : Measurable r)
    (eq : ∀ ω, s ω = r (f ω))
    (cell : ∀ E, MeasurableSet E → d E = c (f ⁻¹' E)) :
    Rated (μ.map f) d a r := by
  have eq' : s = r ∘ f := funext eq
  subst s
  have pre : ∀ {E F}, Span E F → Span (f ⁻¹' E) (f ⁻¹' F) :=
    fun v => ⟨hf v.lo, hf v.hi, preimage_mono v.le⟩
  refine {
    toTariff := h.toTariff
    order := ?_
    size := ?_
    meas := hr
    int := ?_
    due := ?_
    dom := ?_ }
  · intro E F v; rw [cell _ v.lo,cell _ v.hi]; exact h.order (pre v)
  · intro E F v
    rw [cell _ v.lo,cell _ v.hi,h.size (pre v)]
    simp [Measure.real,Measure.map_apply hf (v.hi.diff v.lo)]
  · exact (integrable_map_measure hr.aestronglyMeasurable hf.aemeasurable).mpr h.int
  · intro E F v
    rw [cell _ v.lo,cell _ v.hi,setIntegral_map (v.hi.diff v.lo)
      hr.aestronglyMeasurable hf.aemeasurable]
    exact h.due (pre v)
  · intro E F v t
    have m : Measurable fun x => max (r x - t) 0 := by fun_prop
    rw [cell _ v.lo,cell _ v.hi,setIntegral_map (v.hi.diff v.lo)
      m.aestronglyMeasurable hf.aemeasurable]
    exact h.dom (pre v) t

end OAI.NumberTheory.Langlands.FundamentalCurve.Down
