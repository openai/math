module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeCell.Cell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Bounds

/-!
# Time cell energy
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeCell

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set Real

lemma hasVariation_cutProfile (c : TimeCell) (e : Cut) :
    (c.cutProfile e).HasVariation (3 * exp (c.b/2)) := by
  let f (t : ℝ) := exp (t/2)
  have hf : Monotone f := fun _ _ h ↦ exp_le_exp.mpr (by gcongr)
  have hf' {t} (ht : t ∈ c.span e) := hf (c.span_subset_Icc e ht).2
  have hb := exp_pos (c.b/2)
  intro g
  by_cases hg : c.F.res g = c.g
  · have he : (fun t ↦ (c.cutProfile e).bal ⟨t,g⟩) = (c.span e).indicator f := by
      ext t
      rw [Profile.bal, cutProfile_apply]
      by_cases ht : t ∈ c.span e
      · rw [indicator_of_mem (show (⟨t,g⟩ : TimeAxis) ∈ c.window e from ⟨ht,hg⟩),
          Pi.one_apply, mul_one, indicator_of_mem ht]
      · rw [indicator_of_notMem (show (⟨t,g⟩ : TimeAxis) ∉ c.window e from fun h ↦ ht h.1),
          mul_zero, indicator_of_notMem ht]
    rw [he]
    have hv := (hf.monotoneOn _).variationBound hb.le
      (fun _ _ ↦ (exp_pos _).le) (fun _ h ↦ hf' h)
    have ho : (c.span e).OrdConnected := by cases e <;> simp [span] <;> infer_instance
    refine (hv.indicator ho hb.le (fun t ht ↦ ?_)).mono (by linarith)
    simpa [f,abs_of_pos (exp_pos _)] using hf' ht
  · have he : (fun t ↦ (c.cutProfile e).bal ⟨t,g⟩) = fun _ ↦ 0 := by
      ext t
      rw [Profile.bal, cutProfile_apply, indicator_of_notMem
        (show (⟨t,g⟩ : TimeAxis) ∉ c.window e from fun h ↦ hg h.2), mul_zero]
    rw [he]
    exact (VariationBound.const _ _).mono (by positivity)

theorem energy_cutProfile_le :
    ∃ C > 0, ∀ c : TimeCell, c.dur ≤ 1 → ∀ e,
      (c.cutProfile e).energy ≤ C *
        (log |(NumberField.discr c.F : ℝ)| / c.F.degree + log (2 + 1/c.dur)) *
        exp c.b * c.mass := by
  obtain ⟨C,hC,h⟩ := Profile.energy_cell
  refine ⟨9*C, by positivity, fun c hc e ↦ ?_⟩
  have hs (z) (hz : c.cutProfile e z ≠ 0) :
      c.F.res z.g = c.g ∧ z.t ∈ Icc c.a (c.a+c.dur) := by
    have hm : z ∈ c.window e := mem_of_indicator_ne_zero hz
    rw [dur, add_sub_cancel]
    exact ⟨hm.2, c.span_subset_Icc e hm.1⟩
  refine (h c.F _ (c.atLevel_cutProfile e) _ ⟨c.dur_pos,hc⟩ c.a c.g _ hs
    (c.hasVariation_cutProfile e)).trans (le_of_eq ?_)
  rw [mass, mul_pow, ← exp_nat_mul]
  push_cast
  ring_nf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeCell
