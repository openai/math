module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.Slab
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PartnerControlsForJetPrescription
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Time.Ramp
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Flat.Statement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatePropagation.Rules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FrequencyGraph.LineGraph
import OAI.Analysis.AsymptoticField.ElemBasic


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Rectification

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale]

/-! ## Timing and amplitude for the plate grating -/

section

/-- Small error threshold in T-scaled flux. -/
abbrev whisper : ℝ := Real.exp (-1e5 * Ex.g)

/-- Axial velocity multiplier for unit displacement, at the plate carrier. -/
def weight : 𝓡 := 2 * kd ^ 2 / Flat.imp 0 kd

/-- Single-carrier plate amplitude scale. -/
def strength : 𝓡 := csqrt (U / (4 * weight))

section

theorem weight_pos : 0 < weight :=
  div_pos (mul_pos (by norm_num) (pow_pos (by tfast) _)) (Flat.imp_pos _ (by tfast))

theorem weight_norm : ‖weight‖ = ‖kd‖ := by
  rw [weight, norm_div, norm_mul, norm_pow, Flat.norm_imp _ (by tfast), norm_ofNat_col,
    one_mul, sq, mul_div_cancel_right₀ _ (by tfast)]

private theorem ratio_pos : 0 < U / (4 * weight) :=
  div_pos (cpowN_pos _) (mul_pos (by norm_num) weight_pos)

theorem strength_sq : strength ^ 2 = U / (4 * weight) := sq_csqrt ratio_pos.le

end

lemma plate_cut : Cuttable L := ⟨by tfast, by tfast⟩

variable [Capacity] [Backdrop]

/-- Timing of the plate wave. First-order approximation to ramp times
sqrt(1-gap/(TU)), sufficient for our precision. -/
def fraction : TrigonometricField timeTile :=
  Time.ramp (-(8 * emissionTimescale)) * (1 - (2 * emissionTimescale * U)⁻¹ • Backdrop.gap)

/-- Window times (adjusted) ramp. -/
def depth : TrigonometricField slab :=
  TrigonometricField.fst fraction * cut L

/-- Plate displacement wave, carrier included. -/
def height : Skt :=
  strength • both (tone Label.plate depth)

/-- Corresponding converted flat flux at the carrier. -/
def plateHigh : Skt := (-(2 * kd)) • height

/-- Leading low-frequency converted flux contribution of the plate,
in units with time rescaled by T. -/
def plateLow : Skt :=
  (emissionTimescale * U / 2) • dc (depth ^ 2)

/-- Slowly varying part treated as an axial speed correction.
Combines the plate flux with the startup compensation for the gap. -/
def keel : TrigonometricField slab :=
  TrigonometricField.fst ((2⁻¹ : 𝓡) • (Time.alpha ^ 2 * Backdrop.gap)) +
    (emissionTimescale * U / 2) • (depth ^ 2)

end

/-! ## K-wave startup -/

/-- The charged ramp `Time.alpha` (lifted). -/
abbrev attack : TrigonometricField slab := TrigonometricField.fst Time.alpha

def startFactor : Skt :=
  dc (attack ^ 2)

lemma attack_real : star attack = attack := by rw [attack, star_fst, Time.star_alpha]

lemma norm_attack : ‖attack‖ ≤ 1 := (TrigonometricField.norm_fst _).trans_le Time.norm_alpha

lemma start_low : IsLow startFactor := low_dc _

lemma start_real : star startFactor = startFactor := by
  rw [startFactor, star_dc, star_pow, attack_real]

lemma norm_start : ‖startFactor‖ ≤ 1 := by
  rw [startFactor, norm_dc]
  spend2 [norm_attack]

/-!
## Wave interactions of the backdrop

In time-rescaled units; these are flux terms contributing (via `gz`) to
the converted flat flux.
-/

section

/-- Primary amplitude on the flat strip. -/
abbrev carrierAmp : 𝓡 := cpowN (Ex.g / 2)

variable [Capacity]

def beat (i : trios.Idx) := trios.primary i - trios.partner i

def beatWeight (i : trios.Idx) : 𝓡 :=
  2 / |fixed (TL.a (trios.line i))|

/-- Primary self fields produce a constant. -/
def basic : 𝓡 := ∑ i : trios.Idx, beatWeight i * carrierAmp ^ 2

def partnerSelf (b : trios.Idx → TrigonometricField slab) : TrigonometricField slab :=
  ∑ i, beatWeight i • (b i * star (b i))

/-- Cross-wave contributions. One beat note plus its opposite, per trio slot. -/
def linear (b : trios.Idx → TrigonometricField slab) : Skt :=
  ∑ i, (beatWeight i * carrierAmp) • both (tone (beat i) (star (b i)))

/-- Beats involving partners, for given partner envelopes. -/
def variation (b : trios.Idx → TrigonometricField slab) : Skt :=
  dc (partnerSelf b) + linear b

variable [Backdrop]

def background : Skt :=
  basic • (1 : Skt) + variation Backdrop.aux

def centerpiece : Skt :=
  background - (2⁻¹ : 𝓡) • dc (TrigonometricField.fst Backdrop.gap)

/-- Background, less axial compensation gap/2, times startup alpha^2. -/
def pattern : Skt :=
  startFactor * centerpiece

end

/-! ## Amplitude bounds for the backdrop -/

section

open IsUltrametricDist

variable [Capacity]

omit [Scale] in
lemma beat_low (i) : Label.low (beat i) := by
  rw [beat, Label.low, map_sub, trios.tl_primary, trios.tl_partner, sub_self]

lemma norm_beatWeight (i) : ‖beatWeight i‖ = 1 := by
  rw [beatWeight, norm_div, norm_abs_eq_norm, norm_fixed (trios.a_ne i),
    norm_ofNat_col, div_one]

lemma norm_basic : ‖basic‖ ≤ ‖J‖ := by
  refine norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  spend2 [norm_beatWeight]

variable {b d : trios.Idx → TrigonometricField slab}

lemma variation_add (h : ∀ i, b i = 0 ∨ d i = 0) :
    variation (b + d) = variation b + variation d := by
  rw [variation, variation, variation, add_add_add_comm (dc (partnerSelf b)), ← dc_add]
  congr 1
  · congr 1
    rw [partnerSelf, partnerSelf, partnerSelf, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h i with h | h <;> simp [h]
  rw [linear, linear, linear, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, star_add, tone_add, both_add, smul_add]

lemma variation_zero : variation 0 = 0 := by
  have h := variation_add (b := 0) (d := 0) fun _ => .inl rfl
  simpa using h.symm

lemma variation_real (b) : star (variation b) = variation b := by
  simp only [variation, partnerSelf, linear, star_add, star_dc, star_sum, star_smul,
    star_mul, star_star, star_both, star_trivial]

lemma variation_low (b) : IsLow (variation b) := by
  refine (low_dc _).add (On.sum _ fun i _ => ?_)
  exact ((On.tone (beat_low i) _).both (fun _ h => by rw [Label.low, map_neg, h, neg_zero])).smul _

variable {x : 𝓡 × 𝓡} {r : ℝ}

lemma partnerSelf_at (hb : ∀ i, ‖b i x‖ ≤ r) : ‖partnerSelf b x‖ ≤ r * r := by
  rw [partnerSelf, TrigonometricField.sum_apply]
  refine norm_sum_le_of_forall_le_of_nonneg (mul_self_nonneg _) fun i _ => ?_
  rw [TrigonometricField.smul_apply, TrigonometricField.mul_apply,
    TrigonometricField.star_apply, norm_smul, norm_beatWeight, one_mul,
    norm_mul, norm_star]
  exact mul_self_le_mul_self (norm_nonneg _) (hb i)

lemma norm_partnerSelf (hb : ∀ i, ‖b i‖ ≤ r) : ‖partnerSelf b‖ ≤ r * r :=
  TrigonometricField.norm_le fun _ _ => partnerSelf_at fun
    i => (TrigonometricField.norm_apply_le ..).trans (hb i)

lemma linear_at (hr : 0 ≤ r) (hb : ∀ i, ‖b i x‖ ≤ r) (j) :
    ‖linear b j x‖ ≤ ‖carrierAmp‖ * r := by
  rw [linear, Pack.sum_apply, TrigonometricField.sum_apply]
  refine norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (norm_nonneg _) hr) fun i _ => ?_
  rw [Pack.smul_apply, TrigonometricField.smul_apply, norm_smul, norm_mul, norm_beatWeight, one_mul]
  refine mul_le_mul_of_nonneg_left ((norm_both_tone ..).trans ?_) (norm_nonneg _)
  rw [TrigonometricField.star_apply, norm_star]
  exact hb i

lemma variation_at (hr : 0 ≤ r) (hb : ∀ i, ‖b i x‖ ≤ r) (j) :
    ‖variation b j x‖ ≤ max (r * r) (‖carrierAmp‖ * r) := by
  rw [variation, Pack.add_apply, TrigonometricField.add_apply]
  refine um_add' ?_ (linear_at hr hb j)
  rcases eq_or_ne j 0 with rfl | h
  · rw [dc_apply]
    exact partnerSelf_at hb
  · rw [dc_of_ne _ h, TrigonometricField.zero_apply, norm_zero]
    exact mul_self_nonneg _

lemma norm_variation (hr : 0 ≤ r) (hb : ∀ i, ‖b i‖ ≤ r) :
    ‖variation b‖ ≤ max (r * r) (‖carrierAmp‖ * r) :=
  Packet.norm_le fun j _ _ => variation_at hr
    (fun i => (TrigonometricField.norm_apply_le ..).trans (hb i)) j

variable [Backdrop]

lemma pattern_real : star pattern = pattern := by
  rw [pattern, centerpiece, background, star_mul', start_real, star_sub, star_add, variation_real,
    star_smul, star_trivial, star_one, star_smul, star_trivial, star_dc]
  rw [star_fst, Backdrop.gap_real]

lemma pattern_low : IsLow pattern :=
  start_low.mul (((low_one.smul _).add (variation_low _)).sub ((low_dc _).smul _))

attribute [local spend_rule ↓] norm_dc TrigonometricField.norm_fst

lemma pattern_size : ‖pattern‖ ≤ ‖J‖ ^ 2 := by
  have hv := norm_variation (Real.exp_pos _).le Backdrop.aux_size
  rw [pattern, centerpiece, background]
  spend2 [hv, Backdrop.gap_size, norm_start, norm_basic]

end

/-!
## Spectrum of converted bore flux

Target bounds for use in particle estimates.

* high K waves have size A times a small loss; tinier past
  the short core
* high D waves agree very accurately with the plate wave
* low waves receive direct contributions from primary-auxiliary beats,
  interactions with controls, and the plate wave, up to a tiny remainder;
  packet rates help get differentiated estimates
* beyond the plate scale we allow an axial wake
-/

section

/-- Allowance for flanks of primary profiles differing from their central
values. We can treat this as part of an exterior axial speed. -/
structure TailAt (w : Width) (h : TrigonometricField slab) : Prop where
  «macro» : Packet.Macro w (dc h)
  real : star h = h
  size : ‖h‖ ≤ ‖J‖
  dz : ‖TrigonometricField.dz h‖ ≤ whisper
  center : ∀ x ∈ slab.dom, ‖x.2‖ ≤ Real.exp (1e5 * Ex.g) → ‖h x‖ ≤ whisper
  asleep : ∀ x ∈ slab.dom, Time.alpha x.1 = 0 → h x = 0

abbrev Tail := TailAt .narrow

variable [Capacity]

/-- Contribution of the controls, with an improved bound at times of
little activity in the target jet. -/
structure Commanded (q : Cap.Goal) (c : Skt) : Prop where
  «macro» : Packet.Macro .narrow c
  real : star c = c
  low : c.part Label.low = c
  size : ‖c‖ ≤ Real.exp (0.001 * Ex.g)
  pointwise : ∀ t ∈ timeTile.dom, ∀ r, Real.exp (-0.7 * Ex.g) ≤ r →
    (∀ l, ‖emissionTimescale * cre (q l t)‖ ≤ r) → ∀ i z, ‖c i (t, z)‖ ≤ r
  short : ∀ i x, x ∈ slab.dom → ‖W‖ < ‖x.2‖ → c i x = 0
  asleep : ∀ i, ∀ x ∈ slab.dom, Time.alpha x.1 = 0 → c i x = 0

variable [Backdrop]

/-- Residual of low temporal band in scaled flux after subtracting explicit terms. -/
def lowRemainder (g : Skt) (h : TrigonometricField slab) (c : Skt) : Skt :=
  emissionTimescale • g.part Label.low - (Packet.gz pattern + dc keel + c + dc h)

/-- Target spectrum on converted flux, in the narrow class. -/
structure Spectral (q : Cap.Goal) (g : Skt) : Prop where
  «macro» : Packet.Macro .narrow g
  real : star g = g
  size : ‖g‖ ≤ ‖emissionTimescale‖
  k : ‖g.part Label.isK‖ ≤ ‖A‖ * ‖J‖
  k_far : ∀ i, Label.isK i → ∀ x ∈ slab.dom, Real.exp (0.1 * Ex.b) < ‖x.2‖ →
    ‖g i x‖ ≤ ‖A‖ * Real.exp (-10 * Ex.b)
  d : ‖g.part Label.isD - plateHigh‖ ≤ ‖Ad‖ * ‖kd‖ ^ 10 / ‖L‖
  low : ∃ h c, Tail h ∧ Commanded q c ∧
    ∀ i x, x ∈ slab.dom → ‖x.2‖ ≤ Real.exp 0.17 →
      ‖lowRemainder g h c i x‖ ≤ whisper
  far : ∀ i x, x ∈ slab.dom → Real.exp 0.16 ≤ ‖x.2‖ →
    ‖g i x‖ ≤ Real.exp (-1.01) / zRate .narrow x.2

end

end HarmonicTransfer.Rectification

end

end OAI.MathematicalPhysics.NavierStokes
