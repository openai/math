module

public import OAI.NumberTheory.Langlands.ERealIntegral
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Reverse Fatou for eIntegral
-/

@[expose] public section

namespace OAI.MeasureTheory.Langlands

open NumberTheory.Langlands

open _root_.MeasureTheory Filter Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
variable {F : ι → α → EReal} {f : α → EReal}


theorem limsup_eIntegral_le_of_nonpos
    (hm : ∀ i, AEMeasurable (F i) μ)
    (hF : ∀ i, ∀ᵐ x ∂μ, F i x ≤ 0) (hf : ∀ᵐ x ∂μ, f x ≤ 0)
    (h : ∀ᵐ x ∂μ, limsup (fun i => F i x) l ≤ f x) :
    limsup (fun i => eIntegral μ (F i)) l ≤ eIntegral μ f := by
  have hcoe : Monotone ENNReal.toEReal :=
    fun _ _ => EReal.coe_ennreal_le_coe_ennreal_iff.mpr
  have hto : Monotone EReal.toENNReal := fun _ _ => EReal.toENNReal_le_toENNReal
  simp_rw [eIntegral_nonpos_eq (hF _), eIntegral_nonpos_eq hf]
  let d i x := (-F i x).toENNReal
  let c i := ∫⁻ x, d i x ∂μ
  change limsup (-(ENNReal.toEReal ∘ c)) l ≤ _
  rw [EReal.limsup_neg, EReal.neg_le_neg_iff,
    ← hcoe.map_liminf_of_continuousAt c continuous_coe_ennreal_ereal.continuousAt]
  have hd : ∀ i, AEMeasurable (d i) μ := fun i => (hm i).neg.ereal_toENNReal
  refine hcoe (le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le' hd))
  filter_upwards [h] with x hx
  refine (hto (EReal.neg_le_neg_iff.mpr hx)).trans_eq ?_
  rw [← EReal.liminf_neg]
  exact hto.map_liminf_of_continuousAt _ EReal.continuous_toENNReal.continuousAt

/-- Reverse Fatou with converging majorants. -/
theorem limsup_eIntegral_le
    (hm : ∀ i, AEMeasurable (F i) μ) (hfm : AEMeasurable f μ)
    {g : α → ℝ} {G : ι → α → ℝ}
    (hG : ∀ i, Integrable (G i) μ) (hg : Integrable g μ)
    (hF : ∀ i, ∀ᵐ x ∂μ, F i x ≤ ↑(G i x))
    (hf : ∀ᵐ x ∂μ, f x ≤ ↑(g x))
    (hGlim : ∀ᵐ x ∂μ, Tendsto (fun i => G i x) l (𝓝 (g x)))
    (hGint : Tendsto (fun i => ∫ x, G i x ∂μ) l (𝓝 (∫ x, g x ∂μ)))
    (h : ∀ᵐ x ∂μ, limsup (fun i => F i x) l ≤ f x) :
    limsup (fun i => eIntegral μ (F i)) l ≤ eIntegral μ f := by
  have ui i := (hG i).upperIntegrable.mono (hm i) (hF i)
  have u := hg.upperIntegrable.mono hfm hf
  have hsub : limsup (fun i => eIntegral μ (F i) - ↑(∫ x, G i x ∂μ)) l ≤
      eIntegral μ f - ↑(∫ x, g x ∂μ) := by
    simp_rw [← eIntegral_coe hg, ← eIntegral_coe (hG _),
      ← eIntegral_sub u hg.lowerIntegrable,
      ← eIntegral_sub (ui _) (hG _).lowerIntegrable]
    refine limsup_eIntegral_le_of_nonpos
      (fun i => ((ui i).sub (hG i).lowerIntegrable).1)
      (fun i => (hF i).mono fun _ => EReal.sub_nonpos.mpr)
      (hf.mono fun _ => EReal.sub_nonpos.mpr) ?_
    filter_upwards [h, hGlim] with x hx hx'
    let d (i : ι) := -(G i x : EReal)
    have hd : limsup d l = -(g x : EReal) :=
      Tendsto.limsup_eq ((continuous_coe_real_ereal.neg.tendsto _).comp hx')
    refine (EReal.limsup_add_le (u := fun i => F i x) (v := d)
      (.inr <| by simp [hd]) (.inr <| by simp [hd])).trans ?_
    exact add_le_add hx hd.le
  let d (i : ι) := -(↑(∫ x, G i x ∂μ) : EReal)
  have hd : liminf d l = -(↑(∫ x, g x ∂μ) : EReal) :=
    Tendsto.liminf_eq ((continuous_coe_real_ereal.neg.tendsto _).comp hGint)
  have hh := (EReal.le_limsup_add (u := fun i => eIntegral μ (F i)) (v := d)).trans hsub
  rw [hd, ← sub_eq_add_neg] at hh
  simpa only [EReal.sub_add_cancel] using add_le_add_left hh ↑(∫ x, g x ∂μ)

end OAI.MeasureTheory.Langlands
