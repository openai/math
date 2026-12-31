module

public import OAI.NumberTheory.Langlands.FreqInd
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.FieldLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.PoleTrace
import OAI.NumberTheory.Langlands.TimeGroupIndex
import OAI.NumberTheory.Langlands.FrequencyBound.FrequencyBasic

/-!
# Field wave: formula as an explicit finite sum
-/

public section

namespace OAI.NumberTheory.Langlands

theorem URep.Class.exists_mode_list {H : Type*} [Group H] [TopologicalSpace H]
    (X : URep.Class (TimeGroup H)) :
    ∃ l : List (TimeMode H), X = (l.map fun m => m.irred.val).sum := by
  induction X using mode_induction with
  | zero => exact ⟨[], rfl⟩
  | add X Y hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨l', rfl⟩ := hy
    exact ⟨l ++ l', by simp⟩
  | mode m => exact ⟨[m], by simp⟩

namespace FundamentalCurve.Wave

open Analysis.Langlands Langlands

open _root_.MeasureTheory
open scoped ContDiff

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K] [Wave K]
  [IsTopologicalGroup K] [CompactSpace K] [FieldLaws K] (H : OpenSubgroup K)
  {h : ℝ → ℂ}

omit [MeasurableSpace K] [Wave K] [FieldLaws K] in
lemma goodInd_open : Param.GoodInd H.subtypeₜ where
  isOpenEmbedding := H.isOpen.isOpenEmbedding_subtypeVal
  finiteIndex := by
    change H.toSubgroup.subtype.range.FiniteIndex
    rw [Subgroup.range_subtype]
    infer_instance

lemma mode_integrable (hd : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (m : TimeMode H) :
    Integrable (fun t => angFT h (t - m.2))
      (aggregate freq (m.1.val.ind H.subtypeₜ)) := by
  have hi := ((FieldLaws.time_sub H).bound m.irred.val).integrable_angFT hd hc
  rw [freqSub_irred, freqRestricted_eq_aggregate] at hi
  exact hi.comp_measurable (measurable_id.sub_const _)

/-- Formula of fieldwave (§9). Each summand has type `m.1`, time character
`x ↦ exp(- i m.2 x)`. The last integral uses the additive frequency
assignment (`aggregate`) on the induced representation. -/
theorem field_sum (X : URep.Class (TimeGroup H)) (hd : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (l : List (TimeMode H))
    (hx : X = (l.map fun m => m.irred.val).sum) :
    Lsub H (fun z => h z.1.toAdd * X.char z) = (l.map fun m =>
      ((1 : FRep ℂ H).homDim m.1.rep : ℂ) *
        (laplace h (1 / 2 + Complex.I * (-m.2 : ℝ)) +
         laplace h (-1 / 2 + Complex.I * (-m.2 : ℝ))) -
      ∫ t, angFT h (t - m.2) ∂(aggregate freq (m.1.val.ind H.subtypeₜ))).sum := by
  classical
  have w := FieldLaws.time_sub H
  have hi (Y) := (w.bound Y).integrable_angFT hd hc
  subst X
  rw [w.formula _ hd hc]
  induction l with
  | nil => simp [freqSub_zero, poleTerm_zero]
  | cons m l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx : Measurable (· - m.2) := measurable_id.sub_const _
    have hm := hi m.irred.val
    rw [freqSub_irred, freqRestricted_eq_aggregate] at hm
    rw [← ih, poleTerm_add, poleTerm_irred, homDim_triv, freqSub_add,
      integral_add_measure (hi _) (hi _), freqSub_irred, freqRestricted_eq_aggregate,
      integral_map hx.aemeasurable hm.aestronglyMeasurable]
    split <;> push_cast <;> ring

end FundamentalCurve.Wave
end OAI.NumberTheory.Langlands
