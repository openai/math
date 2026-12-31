module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ResonanceTuning.Score
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.Pattern
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation

import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatePropagation.Rules

/-!
# Palette: prescribing K-wave amplitudes

The `preset` for targeting jets, under general backdrop. Small
partner inputs ride alongside auxiliary backdrop partners in
disjoint slots, so their low beat effects `variation` add exactly.
Also the associated jet bias (`BiasLaw`); and a backdrop option
giving zero bias.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Rectification

open Analysis.AsymptoticField
open scoped FastPack

section

variable [Scale]

/-! ## Paint the partner amplitudes onto the wave packets -/

section

/-- Width for controlled primary amplitudes. -/
abbrev strip : 𝓡 := cpowN (1e6 * Ex.g)

variable [Capacity]

/-- Painted control partner envelopes. -/
def paint (b : Partner trios) (i : trios.Idx) : TrigonometricField slab :=
  TrigonometricField.fst (b i) * cut W

/-- Rectified converted flux contribution in time-rescaled units. -/
def command (b : Partner trios) : Skt :=
  Packet.gz (startFactor * variation (paint b))

variable [Backdrop]

/-- Partner envelopes including backdrop. -/
def palette (b : Partner trios) (i : trios.Idx) : TrigonometricField slab :=
  Backdrop.aux i + paint b i

/-- Primary and partner envelopes, as a `ResonanceTuning.Score`. -/
def preset (b : Partner trios) : ResonanceTuning.Score trios :=
  (fun _ => carrierAmp • cut strip, palette b)

end

/-! ## Rectified pressure beats: support and symbol rates -/

section

open ResonanceTuning Packet

variable {w : Width} {f : TrigonometricField slab}

/-! ### Startup times short notes

The amplitudes on the score are short in space so we can modulate
them freely; however we need startup even here to meet the Era
rate requirement. -/

lemma attack_rates (w) : WithRates w attack := .fst (ResonanceTuning.slow_alpha w)

lemma start_rates (w) : Macro w startFactor := by
  rw [startFactor, sq]
  exact ((attack_rates w).mul (attack_rates w)).dc

lemma attack_era {x} (hx : x ∈ slab.dom) (h : Era x.1) : attack x = 0 := by
  rw [attack, TrigonometricField.fst_apply _ hx]
  exact alpha_wait hx.1 (cut_era h)

lemma sounded (hf : Note w f) : WithRates w (attack * f) := by
  refine ⟨(attack_rates w).t.mul hf.t, ?_⟩
  have hz : ZR ‖rho‖ (attack * f) := (ZR.fst _ (norm_nonneg _)).mul hf.z
  refine hz.actual (norm_nonneg _) fun x hx hn => ?_
  rw [TrigonometricField.mul_apply] at hn
  have he : ¬ Era x.1 := fun h => left_ne_zero_of_mul hn (attack_era hx h)
  have hx' : ‖x.2‖ ≤ ‖B‖ := (hf.short x hx (right_ne_zero_of_mul hn)).trans (by tfast)
  rw [eRate_eq _ _ hx', eraRate_of_not _ he]
  exact le_refl _

lemma sounded_tone (hf : Note w f) (i) : Macro w (tone i (attack * f)) := by
  refine (sounded hf).tone i fun x hx hn => ?_
  rw [TrigonometricField.mul_apply] at hn
  rw [← norm_mul]
  spend2 [hf.short x hx (right_ne_zero_of_mul hn), Label.norm_k_le]

lemma sounded_self (hf : Note w f) :
    Macro w (startFactor * dc (f * star f)) := by
  have h := (sounded hf).dc
  rw [startFactor, ← dc_mul, sq, mul_mul_mul_comm attack attack,
      ← attack_real, show star attack * star f = star (attack * f) by rw [star_mul'],
      attack_real, dc_mul, ← star_dc]
  exact h.mul h.star

lemma sounded_cross (hf : Note w f) (i) :
    Macro w (startFactor * tone i (star f)) := by
  have h := ((attack_rates w).dc).mul (sounded_tone hf (-i)).star
  rw [star_tone, neg_neg, star_mul', attack_real, dc_mul_tone] at h
  rw [startFactor, dc_mul_tone, sq, mul_assoc]
  exact h

lemma macro_self [Capacity] {f : trios.Idx → TrigonometricField slab}
    (hf : ∀ i, Note w (f i)) :
    Macro w (startFactor * dc (partnerSelf f)) := by
  rw [partnerSelf, dc_sum, Finset.mul_sum]
  apply Macro.sum
  intro i _
  rw [dc_smul, mul_smul_comm]
  exact (sounded_self (hf i)).smul _

lemma macro_linear [Capacity] {f : trios.Idx → TrigonometricField slab}
    (hf : ∀ i, Note w (f i)) :
    Macro w (startFactor * linear f) := by
  rw [linear, Finset.mul_sum]
  apply Macro.sum
  intro i _
  rw [mul_smul_comm, mul_both _ _ start_real]
  exact (macro_both (sounded_cross (hf i) _)).smul _

lemma macro_variation [Capacity] {f : trios.Idx → TrigonometricField slab}
    (hf : ∀ i, Note w (f i)) :
    Macro w (startFactor * variation f) := by
  rw [variation, mul_add]
  exact (macro_self hf).add (macro_linear hf)

/-! ### The primary strip -/

lemma cut_strip : Cuttable strip := ⟨by tfast, by tfast⟩

lemma main_note (w) : Note w (carrierAmp • cut strip) := by
  refine ⟨rate_smul (tr_cut strip w) _, rate_smul cut_strip.rho_rate _, ?_, ?_⟩
  · intro x hx hn
    refine le_trans (b := ‖strip‖) (le_of_not_gt fun h => hn ?_) (by tfast)
    rw [TrigonometricField.smul_apply, cut_strip.zero hx h, smul_zero]
  spend2 [cut_strip.size]

/-! ### Partner notes -/

lemma cut_paint : Cuttable W := ⟨by tfast, by tfast⟩

variable [Capacity] {b : Partner trios}

lemma paint_root (hb : b ∈ trios.partnerBox w) (i) (h : i.2 ≠ 0) : paint b i = 0 := by
  rw [paint, hb.2.2 i h, map_zero, zero_mul]

lemma paint_short (b i) (x) (hx : x ∈ slab.dom) (h : ‖W‖ < ‖x.2‖) : paint b i x = 0 := by
  rw [paint, TrigonometricField.mul_apply]
  exact mul_eq_zero_of_right _ (cut_paint.zero hx h)

lemma paint_center (b i) (x) (hx : x ∈ slab.dom) (h : ‖x.2‖ < ‖W‖) :
    paint b i x = b i x.1 := by
  rw [paint, TrigonometricField.mul_apply,
    TrigonometricField.fst_apply _ hx, cut_paint.one hx h, mul_one]

lemma paint_size (hb : b ∈ trios.partnerBox w) (i) :
    ‖paint b i‖ ≤ Real.exp (-0.499 * Ex.g) := by
  refine (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) cut_paint.size).trans ?_)
  rw [TrigonometricField.norm_fst]
  exact (norm_le_pi_norm b i).trans hb.1

lemma paint_note (hb : b ∈ trios.partnerBox w) (i) : Note w (paint b i) := by
  refine ⟨(rate_t_fst (hb.2.1 i)).mul (tr_cut W w),
    (ZR.fst _ (norm_nonneg _)).mul cut_paint.rho_rate, ?_,
    (paint_size hb i).trans (by tfast)⟩
  intro x hx hn
  exact (le_of_not_gt fun h => hn (paint_short b i x hx h)).trans (by tfast)

lemma command_macro (hb : b ∈ trios.partnerBox w) : Macro w (command b) :=
  (macro_variation (paint_note hb)).gz

lemma command_low (b) : IsLow (command b) :=
  (start_low.mul (variation_low _)).gz

lemma command_real (b) : star (command b) = command b := by
  rw [command, ← gz_star, star_mul', start_real, variation_real]

variable [Backdrop]

lemma aux_note (w) (i) : Note w (Backdrop.aux i) := by
  refine ⟨TR.widen (Backdrop.aux_rateT i) w, Backdrop.aux_rateZ i, ?_,
    (Backdrop.aux_size i).trans (by tfast)⟩
  intro x hx hn
  exact (le_of_not_gt fun h => hn (Backdrop.aux_short i x hx h)).trans (by tfast)

lemma pattern_macro : Macro .narrow pattern := by
  rw [pattern, centerpiece, mul_sub, background, mul_add]
  have hs := start_rates .narrow
  have hg := WithRates.fst (w := .narrow) Backdrop.gap_slow
  exact ((hs.mul (Macro.one.smul _)).add (macro_variation (aux_note _))).sub
    (hs.mul (hg.dc.smul _))

lemma palette_short (b i) (x) (hx : x ∈ slab.dom) (h : ‖W‖ < ‖x.2‖) :
    palette b i x = 0 := by
  rw [palette, TrigonometricField.add_apply,
    paint_short b i x hx h, Backdrop.aux_short i x hx h, add_zero]

lemma variation_palette (hb : b ∈ trios.partnerBox w) :
    variation (palette b) = variation Backdrop.aux + variation (paint b) := by
  refine variation_add fun i => ?_
  by_cases hi : i.2 = 0
  · exact .inl (Backdrop.aux_root i hi)
  · exact .inr (paint_root hb i hi)

lemma preset_valid (hb : b ∈ trios.partnerBox w) : (preset b).Valid w := by
  refine ⟨fun _ => main_note w, fun i => ?_⟩
  change Note w (palette b i)
  rw [palette]
  by_cases hi : i.2 = 0
  · rw [Backdrop.aux_root i hi, zero_add]
    exact paint_note hb i
  · rw [paint_root hb i hi, add_zero]
    exact aux_note w i

lemma preset_rig : RigOn preset Set.univ := by
  unfold preset
  refine RigOn.prodMk (.const _) (RigOn.pi fun i => ?_)
  unfold palette paint
  refine RigOn.add (.const _) (RigOn.mul ?_ (.const _))
  exact RigOn.cmap (rigOn_apply (E := fun _ => TrigonometricField timeTile) i)
    (TrigonometricField.fst : TrigonometricField timeTile →L[𝓒] TrigonometricField slab)

end

/-! ## Bias and the no-bias case -/

variable [Capacity] [Backdrop] [Meters] [Shade]

/-- Bias = probe response to pattern. -/
class BiasLaw : Prop where
  formula (l) : Shade.bias l = emissionTimescale⁻¹ • readProbe l (Packet.gz pattern)

end

theorem biasStep : WStep (Backdrop Meters) (Shade : BiasLaw) := by
  filter_upwards
  intros
  let inst : Shade := ⟨fun l => emissionTimescale⁻¹ • readProbe l (Packet.gz pattern)⟩
  exact ⟨inst, ⟨fun _ => rfl⟩⟩

/-- Simple backdrop with zero target pattern. -/
class Dark [Scale] [Capacity] [Backdrop] : Prop where
  zero : pattern = 0

theorem dark : WStep (Capacity) (Backdrop : Dark) := by
  filter_upwards
  intros
  have h1 : Cap.Slow .narrow 1 := .one (fun _ _ => norm_nonneg _)
  -- With no additional waves, only the primary self-beats contribute
  -- to the constant background. Cancel this through the gap.
  let inst : Backdrop := {
    aux := fun _ => 0
    aux_root _ _ := rfl
    aux_short _ _ _ _ := rfl
    aux_size _ := by rw [norm_zero]; exact (Real.exp_pos _).le
    aux_rateT _ := .zero
    aux_rateZ _ := .zero
    gap := (2 * basic) • 1
    gap_size := by spend2 [norm_basic]
    gap_slow := h1.smul_real _
    gap_real := by rw [star_smul, star_trivial, star_one]
  }
  refine ⟨inst, ⟨?_⟩⟩
  have ha : Backdrop.aux = 0 := rfl
  have hg : TrigonometricField.fst Backdrop.gap = ((2 * basic) • 1 : TrigonometricField slab) := rfl
  rw [pattern, centerpiece, background, ha, hg, variation_zero, add_zero, dc_smul, dc_one,
    smul_smul, inv_mul_cancel_left₀ (by norm_num : (2 : 𝓡) ≠ 0), sub_self, mul_zero]

theorem noBias : WStep (Dark BiasLaw) (: NoShade) := by
  filter_upwards
  intros
  exact ⟨fun _ => by rw [BiasLaw.formula, Dark.zero, map_zero, map_zero, smul_zero]⟩

end HarmonicTransfer.Rectification

end

end OAI.MathematicalPhysics.NavierStokes
