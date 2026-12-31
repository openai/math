module

public import OAI.NumberTheory.Langlands.Lovasz
public import OAI.Combinatorics.Langlands.FlagLayerTheorem.FlagLayerAPI
public import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.MeasureTheory.Langlands.ReverseFatou

/-!
# Neutral degree: vanishing criterion, clipping
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace OAI.NumberTheory.Langlands

universe u
variable {L : Type u} [CompleteLattice L] [Ranked L]

namespace Degree.Neutral

open MeasureTheory.Langlands

variable {D : Degree L} (h : D.Neutral) (F : Score L)
include h

theorem limsup_lovasz_le [MetricSpace L] [RankMetric L]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot] {f : ι → Score L}
    (hp : ∀ᵐ t, Tendsto (fun i => (f i).ge t) l (𝓝 (F.ge t))) :
    limsup (fun i => D.lovasz (f i)) l ≤ D.lovasz F := by
  refine limsup_eIntegral_le_of_nonpos (fun _ => (D.measurable_layer _).aemeasurable)
    (fun _ => ae_of_all _ (h.layer_nonpos _)) (ae_of_all _ (h.layer_nonpos _)) ?_
  filter_upwards [hp] with t ht
  simp_rw [h.layer_eq]
  exact (limsup_le_iff).mpr fun _ hr => ht.eventually (D.upperSemicontinuous _ _ hr)

variable [CutOK L]

theorem lovasz_eq_zero_iff : D.lovasz F = 0 ↔ ∀ t, D (F.ge t) = 0 := by
  constructor
  · intro hv t
    let := Ranked.metricSpace L
    rw [lovasz, eIntegral_nonpos_eq (ae_of_all _ (h.layer_nonpos _))] at hv
    have hz : ∀ᵐ s, 0 ≤ D (F.ge s) := by
      have e : ∫⁻ s, (-D.layer F s).toENNReal = 0 := by simpa using hv
      filter_upwards [(lintegral_eq_zero_iff (D.measurable_layer F).neg.ereal_toENNReal).mp e]
        with s hs
      simpa [h.layer_eq] using EReal.toENNReal_eq_zero_iff.mp hs
    obtain ⟨u, _, hu, ht⟩ := (Measure.dense_of_ae hz).exists_seq_strictMono_tendsto t
    have lim : Tendsto (fun n => F.ge (u n)) atTop (𝓝 (F.ge t)) :=
      (F.tendsto_ge_left t).comp (tendsto_nhdsWithin_iff.mpr
        ⟨ht, .of_forall fun n => (hu n).1⟩)
    exact (h.1 _).antisymm ((D.usc.isClosed_preimage 0).mem_of_tendsto lim
      (.of_forall fun n => (hu n).2))
  · intro he
    have hz : D.layer F = fun _ => 0 := funext fun t => (h.layer_eq ..).trans (he t)
    rw [lovasz, hz, eIntegral_zero]

theorem lovasz_le_clip (a b : ℝ) : D.lovasz F ≤ D.lovasz (F.clip a b) := by
  refine eIntegral_mono fun t => ?_
  rw [h.layer_eq, h.layer_eq, Score.ge_clip]
  split
  · rw [h.2]; exact h.1 _
  split
  · exact le_rfl
  rw [D.bot]; exact h.1 _

theorem tendsto_lovasz_clip {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {a b : ι → ℝ} (ha : Tendsto a l atBot) (hb : Tendsto b l atTop) :
    Tendsto (fun i => D.lovasz (F.clip (a i) (b i))) l (𝓝 (D.lovasz F)) := by
  let := Ranked.metricSpace L
  refine tendsto_order.2 ⟨fun _ hr => .of_forall fun _ => hr.trans_le (h.lovasz_le_clip ..),
    fun _ hr => eventually_lt_of_limsup_lt ((h.limsup_lovasz_le _ ?_).trans_lt hr)⟩
  refine ae_of_all _ fun t => tendsto_const_nhds.congr' ?_
  filter_upwards [ha.eventually (eventually_lt_atBot t), hb.eventually (eventually_ge_atTop t)]
    with i hi hj
  rw [Score.ge_clip, ite_eq_right hi.not_ge, ite_eq_left hj]

end Degree.Neutral

namespace FlagDegree

open Combinatorics.Langlands

variable [CutOK L] [FlagLayerTheorem.{u}] (d : FlagDegree L)

attribute [local irreducible] Degree.lovasz

theorem degree_neutral_iff : d.degree.Neutral ↔ ∀ y, d y ≤ 0 := by
  constructor
  · intro h y
    rw [← FlagLayerTheorem.lovasz]
    exact h.lovasz_nonpos _
  · intro h
    have hn : ∀ a, d.degree a ≤ 0 := fun a => (FlagLayerTheorem.degree_val ..).trans_le (h _)
    refine ⟨hn, (hn _).antisymm ?_⟩
    have hv := h (.constant (-1))
    rw [← FlagLayerTheorem.lovasz, Score2.toScore_constant, Degree.lovasz_constant] at hv
    simpa using hv

theorem eq_zero_iff (h : ∀ y, d y ≤ 0) (x : Score2 L) :
    d x = 0 ↔ ∀ t, d (.ind (x.ge t)) = 0 := by
  rw [← FlagLayerTheorem.lovasz, (d.degree_neutral_iff.mpr h).lovasz_eq_zero_iff]
  simp_rw [FlagLayerTheorem.degree_val]

end FlagDegree
end OAI.NumberTheory.Langlands
