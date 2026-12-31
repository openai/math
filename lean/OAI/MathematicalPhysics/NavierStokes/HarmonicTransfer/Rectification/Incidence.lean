module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rectification.Chorus

import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EstimatePropagation.Rules
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic

/-!
# Incidence: displacement times velocity

Between `Chorus` and `Flux`. Low temporal `exposure` of displacement
times flat axial velocity gives the leading radial integral. We use:

1. K pressure waves (beats evaluated already in `Chorus`);
2. The graph tests `Graph.Tested` in `Delivery`. For the actual
   velocity/integral insertions, see `Flux`; here we keep it algebraic,
   with flat velocity estimates `Sight` temporarily assumed. We also
   get back bounds on graph flux at all high frequencies, and a K-tail
   estimate by leading-symbol approximations (high-mode kinematics
   together with `Graph.Tested.yK`), used for `Spectral`.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Rectification

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale]

open Packet

/-! ## Diagonal bands in a low product -/

section

abbrev dPart := band Label.isD

abbrev kPart := band Label.isK

abbrev highPart := band (fun i => ¬Label.low i)

variable (p : Label → Prop) (f g : Skt)

lemma norm_band_le {r} (hr : 0 ≤ r) (h : ∀ i, p i → ‖f i‖ ≤ r) : ‖band p f‖ ≤ r := by
  refine Pack.norm_le fun i => ?_
  by_cases hi : p i
  · rw [band_pos _ _ hi]; exact h i hi
  rw [band_neg _ _ hi, norm_zero]; exact hr

lemma norm_band_sub_le {r} (hr : 0 ≤ r) (hg : On p g)
    (h : ∀ i, p i → ‖f i - g i‖ ≤ r) : ‖band p f - g‖ ≤ r := by
  rw [← hg.eq, ← map_sub]
  exact norm_band_le _ _ hr h

lemma low_high : lowPart f + highPart f = f := Pack.part_add_not ..

lemma split_high : highPart f = dPart f + kPart f := by
  refine Pack.ext fun i => ?_
  rw [Pack.add_apply]
  rcases i.cases with h | h | h
  · rw [band_pos _ _ h.not_low, band_neg _ _ h.not_isD, band_pos _ _ h, zero_add]
  · rw [band_pos _ _ h.not_low, band_pos _ _ h, band_neg _ _ h.not_isK, add_zero]
  · rw [band_neg _ _ (not_not.mpr h), band_neg _ _ h.not_isD, band_neg _ _ h.not_isK, add_zero]

lemma low_mul_high {f g} (hf : IsLow f) (hg : On (fun i => ¬Label.low i) g) :
    lowPart (f * g) = 0 := by
  have h : On (fun i => ¬Label.low i) (f * g) := On.mul hf hg fun i j hi hj => by
    rw [Label.low, map_add, hi, zero_add]; exact hj
  exact h.disjoint fun _ h => h

private lemma diag {f f' g g' : Skt}
    (h : lowPart (f * g') = 0) (h' : lowPart (g * f') = 0) :
    lowPart ((f + f') * (g + g')) = lowPart (f * g) + lowPart (f' * g') := by
  rw [add_mul, mul_add, mul_add, map_add, map_add, map_add, h, mul_comm f' g,
    h', add_zero, zero_add]

lemma low_mul :
    lowPart (f * g) =
      lowPart (lowPart f * lowPart g) + lowPart (dPart f * dPart g) +
      lowPart (kPart f * kPart g) := by
  have lo (f g) : lowPart (lowPart f * highPart g) = 0 :=
    low_mul_high (on_band _ _) (on_band _ _)
  have hi (f g) : lowPart (dPart f * kPart g) = 0 := low_cross (on_band _ _) (on_band _ _)
  calc lowPart (f * g)
    _ = lowPart ((lowPart f + highPart f) * (lowPart g + highPart g)) := by rw [low_high, low_high]
    _ = _ := by
      rw [diag (lo f g) (lo g f), split_high, split_high, diag (hi f g) (hi g f), add_assoc]

/-- Compare to target D and K terms before taking the low band. -/
lemma diagonal {x y : Skt} {r : ℝ}
    (hl : ‖lowPart f * lowPart g‖ ≤ r)
    (hd : ‖dPart f * dPart g - x‖ ≤ r)
    (hk : ‖kPart f * kPart g - y‖ ≤ r) :
    ‖lowPart (f * g) - (lowPart x + lowPart y)‖ ≤ r := by
  rw [low_mul, add_sub_add_comm, add_sub_assoc, ← map_sub, ← map_sub,
    ← map_add, ← map_add]
  exact (norm_band ..).trans (um_add (um_add hl hd) hk)

lemma product_error {f g x y : Skt} {r : ℝ}
    (hf : ‖(f - x) * y‖ ≤ r) (hg : ‖f * (g - y)‖ ≤ r) :
    ‖f * g - x * y‖ ≤ r := by
  rw [← sub_add_sub_cancel (f * g) (f * y), ← mul_sub, ← sub_mul]
  exact um_add hg hf

end

attribute [local spend_rule ↓] norm_band

/-!
## Displacement times velocity: low-band incidence

After computing K beats concretely we now contract against the
velocity. The low-part product splits into diagonal bands:
low-low is negligible; D carries the plate; K carries the chorus.
-/

section

namespace Graph

variable [Capacity] [Backdrop] [Vacuum] {r : Graph} {w : Width}

/-- D-band relative error (velocity), expressed in absolute units. -/
abbrev fuzz : ℝ := ‖Ad‖ * ‖kd‖ ^ 6 / ‖L‖

/-- Required estimates for leading flat-bore velocity. -/
structure Sight (r : Graph) : Prop where
  lowX : ‖lowPart r.vx‖ ≤ Real.exp (-0.56)
  lowA : ‖lowPart r.va‖ ≤ Real.exp (-0.56)
  dX : ‖dPart r.vx - weight • height‖ ≤ fuzz
  dA : ‖dPart r.va‖ ≤ fuzz

namespace Tested
variable (hr : r.Tested w)
include hr

lemma lowY : ‖lowPart r.y‖ ≤ Real.exp (-0.56) :=
  norm_band_le _ _ (by tfast) hr.y_low

lemma lowF : ‖lowPart r.f‖ ≤ Real.exp (-0.56) :=
  norm_band_le _ _ (by tfast) hr.f_low

lemma dY : ‖dPart r.y - height‖ ≤ ‖A‖ * Real.exp (-0.145) :=
  norm_band_sub_le _ _ _ (by tfast) height_pair.d hr.yD

private lemma match_chorus {l} {u : TrigonometricField slab} (hu : ‖u - r.p l‖ ≤ kError) :
    ‖u - A • chorus r.b r.p l‖ ≤ ‖A‖ * fog := by
  rw [← sub_add_sub_cancel u (r.p l)]
  exact um_add (hu.trans (by tfast))
    ((Pack.norm_apply_le (r.p - A • chorus r.b r.p) l).trans hr.primary.error)

lemma kY : ‖kPart r.y - (A / K) • reply r.b r.p‖ ≤ ‖A / K‖ * fog := by
  refine norm_band_sub_le _ _ _ (by tfast) ((reply_k _ _).smul _) fun i hi => ?_
  have he : ‖key i * K‖ = ‖K‖ := by rw [norm_mul, key_norm hi, one_mul]
  apply le_of_mul_le_mul_left _ (show 0 < ‖key i * K‖ by rw [he]; tfast)
  rw [Pack.smul_apply, ← norm_smul, he, smul_sub, smul_smul, mul_assoc (key i),
    mul_div_cancel₀ _ (by tfast), mul_comm _ A, mul_smul A, key_reply]
  exact (hr.match_chorus (hr.yK i hi)).trans (by tfast)

lemma kX : ‖kPart r.vx - A • chorus r.b r.p‖ ≤ ‖A‖ * fog :=
  norm_band_sub_le _ _ _ (by tfast) ((chorus_k _ _).smul _) fun i hi =>
    hr.match_chorus (hr.vxK i hi)

lemma kA : ‖kPart r.va‖ ≤ kError := norm_band_le _ _ (by tfast) hr.vaK

lemma kY_size : ‖kPart r.y‖ ≤ ‖A / K‖ * ‖J‖ :=
  um_pass (hr.kY.trans (by tfast)) (by spend2 [hr.primary.reply_size])

lemma dY_size : ‖dPart r.y‖ ≤ ‖Ad‖ :=
  um_pass (hr.dY.trans (by tfast)) height_size

variable (hv : Sight r)
include hv

lemma incidentX :
    ‖emissionTimescale • lowPart (r.y * r.vx) -
      (plateLow + lowPart (reply r.b r.p * chorus r.b r.p))‖ ≤
      whisper := by
  have h : ‖lowPart (r.y * r.vx) - (lowPart (height * (weight • height)) +
      lowPart (((A / K) • reply r.b r.p) * (A • chorus r.b r.p)))‖ ≤
        whisper / ‖emissionTimescale‖ := by
    apply diagonal
    · spend2 [hr.lowY, hv.lowX]
    · apply product_error
      · spend2 [hr.dY, weight_norm, height_size]
      · spend2 [hr.dY_size, hv.dX]
    · apply product_error
      · spend2 [hr.kY, hr.primary.chorus_size]
      · spend2 [hr.kY_size, hr.kX]
  rw [le_div_iff₀' (by tfast), ← norm_smul, smul_sub, smul_add, beat_axial] at h
  rwa [smul_mul_assoc, mul_smul_comm, smul_smul, map_smul, smul_smul,
    show emissionTimescale * ((A / K) * A) = 1 by tfast, one_smul] at h

lemma incidentA : ‖emissionTimescale • lowPart (r.y * r.va)‖ ≤ whisper := by
  rw [norm_smul, ← le_div_iff₀' (by tfast), low_mul]
  spend2 [hr.lowY, hv.lowA, hr.dY_size, hv.dA, hr.kY_size, hr.kA]

end Tested

/-- Low pressure-wave beats in axial integral, in units rescaled by T. -/
def exposure (r : Graph) :=
  pattern + dc keel + startFactor * variation (paint r.b) + dc (wing r.p)

omit [Vacuum] in
lemma exposure_low (r : Graph) : IsLow r.exposure :=
  ((pattern_low.add (low_dc _)).add (start_low.mul (variation_low _))).add (low_dc _)

namespace Tested
variable (hr : r.Tested w)
include hr

lemma exposure_macro : Macro w r.exposure :=
  ((pattern_macro.widen.add keel_rates.dc.widen).add
    (macro_variation (paint_note hr.primary.box))).add hr.primary.flank.macro

lemma exposure_beats (hv : Sight r) :
    ‖emissionTimescale • lowPart (r.y * r.vx) - r.exposure‖ ≤ whisper := by
  refine um_trans (hr.incidentX hv) ?_
  rw [exposure, add_comm pattern, keel_add_pattern, add_assoc plateLow,
    add_assoc plateLow, add_sub_add_left_eq_sub, ← mul_add, add_comm _ (dc _)]
  exact hr.primary.returns

/-- Global formula, using the representation as derivatives of
radial integrals `x` (axial) and `a` (angular). -/
lemma incidence (hv : Sight r)
    (x a : Skt) (hm : Macro w x)
    (hx : ‖x - r.y * r.vx‖ ≤ Real.exp (-1.05)) (ha : ‖a - r.y * r.va‖ ≤ Real.exp (-1.05))
    (he : r.g - r.f = gz x + da a) :
    Formula (r.g - r.f) (wing r.p) r.b := by
  have tiny {p q} (h : ‖p - q‖ ≤ Real.exp (-1.05)) :
      ‖emissionTimescale • lowPart p - emissionTimescale • lowPart q‖ ≤ whisper := by
    rw [← smul_sub, ← map_sub]
    spend2 [h]
  have ha' : ‖da (emissionTimescale • lowPart a)‖ ≤ whisper :=
    (da_bound _).trans (um_pass (tiny ha) (hr.incidentA hv))
  have hx' : ‖gz (emissionTimescale • lowPart x - r.exposure)‖ ≤ whisper := by
    have hm' : Macro w (emissionTimescale • lowPart x) := (hm.part _).smul emissionTimescale
    have hl' : IsLow (emissionTimescale • lowPart x) := (on_band _ _).smul _
    exact (low_gz (hm'.sub hr.exposure_macro) (hl'.sub (exposure_low r))).trans
      (um_trans (tiny hx) (hr.exposure_beats hv))
  have hp : gz r.exposure = gz pattern + dc keel + command r.b + dc (wing r.p) := by
    rw [exposure, map_add, map_add, map_add, gz_dc, gz_dc]; rfl
  rw [Formula, lowRemainder, ← hp]
  change ‖emissionTimescale • lowPart (r.g - r.f) - _‖ ≤ _
  rw [he, map_add, band_gz, band_da, smul_add, add_sub_right_comm,
    ← ContinuousLinearMap.map_smul_of_tower,
    ← ContinuousLinearMap.map_smul_of_tower da,
    ← map_sub]
  exact um_add hx' ha'

/-- Companion estimate for the first radial Taylor term in evaluating
velocity on the graph. Now K/K beats are negligible (relative to
`U`), but still need the D/D leading term. -/
lemma radial {c d : Skt} (hn : ‖d‖ ≤ ‖Ad‖ * ‖kd‖ ^ 2)
    (hl : ‖lowPart c‖ ≤ Real.exp (-0.41))
    (hd : ‖dPart c - d‖ ≤ ‖A‖)
    (hk : ‖kPart c‖ ≤ ‖K‖ * (‖A‖ * ‖J‖)) :
    ‖lowPart (r.y * c) - lowPart (height * d)‖ ≤ pilotErr * ‖U‖ := by
  rw [← add_zero (lowPart (height * d)), ← map_zero lowPart]
  apply diagonal
  · spend2 [hr.lowY, hl]
  · apply product_error
    · spend2 [hr.dY, hn]
    · spend2 [hr.dY_size, hd]
  · rw [sub_zero]
    spend2 [hr.kY_size, hk]

end Tested

end Graph

end

/-! ## Recovering high graph flux from kinematics -/

section

namespace Graph.Tested
variable [Capacity] [Backdrop] [Vacuum] {r : Graph} {w : Width}
variable (hr : r.Tested w) {i : Label}
include hr

/-! ### D-band -/

private lemma d_temporal (hi : i.isD) :
    ‖dt r.y i - dt height i‖ ≤ fuzz := by
  let e := r.y - height
  have he : ‖e i‖ ≤ ‖A‖ * Real.exp (-0.145) := hr.yD i hi
  have hm : Macro w e := hr.good_y.macro.sub height_good.macro.widen
  rw [← Pack.sub_apply, ← map_sub]
  change ‖TrigonometricField.dt (e i)‖ ≤ _
  let v := (cI * Label.ω i) • e i
  refine um_pass (y := -v) ?_ ?_
  · rw [sub_neg_eq_add]
    apply (hm.t i).norm_dt_add.trans
    exact (mul_le_mul w.tRate_le he (norm_nonneg _) (norm_nonneg _)).trans (by tfast)
  · unfold v
    spend2 [hi.norm_ω, he]

lemma d_red (hi : i.isD) :
    ‖red r.f i - red plateHigh i‖ ≤ fuzz := by
  refine um_trans ((hr.high i hi.not_low).trans (by tfast)) ?_
  refine um_trans (hr.d_temporal hi) ?_
  rw [norm_sub_rev, ← Pack.sub_apply]
  spend2 [height_kin]

lemma dF : ‖dPart r.f - plateHigh‖ ≤ fuzz := by
  refine norm_band_sub_le _ _ _ (by tfast) plateHigh_pair.d (fun i hi => ?_)
  rw [← Pack.sub_apply,
    ← (hr.good_f.macro.sub plateHigh_good.macro.widen).z.norm_red_coeff hi.not_low, map_sub]
  exact hr.d_red hi

/-! ### K-band -/

lemma k_red (hi : i.isK) : ‖red r.f i‖ ≤ ‖A‖ * ‖J‖ := by
  refine um_pass ((hr.high i hi.not_low).trans (by tfast)) ?_
  change ‖TrigonometricField.dt (r.y i)‖ ≤ _
  apply (TrigonometricField.dt_bound _).trans
  rw [← band_pos _ _ hi]
  exact (mul_le_mul_of_nonneg_left
    ((Pack.norm_apply_le ..).trans hr.kY_size) (norm_nonneg _)).trans (by tfast)

lemma kF : ‖kPart r.f‖ ≤ ‖A‖ * ‖J‖ := by
  refine norm_band_le _ _ (by tfast) fun i hi => ?_
  rw [← hr.good_f.macro.z.norm_red_coeff hi.not_low]
  exact hr.k_red hi

abbrev kTail : ℝ := ‖A‖ * Real.exp (-10 * Ex.b)

/-! ### Tail -/

variable {x : 𝓡 × 𝓡}

private lemma velocity_tail (hi : i.isK) (hx : x ∈ slab.dom)
    (hz : Real.exp (0.1 * Ex.b) < ‖x.2‖) :
    ‖K‖ * ‖r.y i x‖ ≤ kTail := by
  rw [← one_mul ‖K‖, ← key_norm hi, ← norm_mul, ← norm_smul]
  refine um_pass (y := r.p i x) ?_ ?_
  · rw [← TrigonometricField.smul_apply, ← TrigonometricField.sub_apply]
    exact (TrigonometricField.norm_apply_le ..).trans ((hr.yK i hi).trans (by tfast))
  · exact (hr.primary.matches.tail i _ hx.1 _ hz).trans (by tfast)

private lemma red_tail (hi : i.isK) (hx : x ∈ slab.dom)
    (hz : Real.exp (0.1 * Ex.b) < ‖x.2‖) : ‖red r.f i x‖ ≤ kTail := by
  refine um_pass (y := dt r.y i x) ?_ ?_
  · rw [← TrigonometricField.sub_apply, ← Pack.sub_apply]
    spend2 [hr.high i hi.not_low]
  refine um_pass (y := -((cI * Label.ω i) • r.y i x)) ?_ ?_
  · rw [sub_neg_eq_add, ← TrigonometricField.smul_apply, ← TrigonometricField.add_apply]
    refine (TrigonometricField.norm_apply_le ..).trans ((hr.good_y.macro.t i).norm_dt_add.trans ?_)
    exact (mul_le_mul w.tRate_le ((Pack.norm_apply_le ..).trans hr.norm_y)
      (norm_nonneg _) (norm_nonneg _)).trans (by tfast)
  · rw [norm_neg, norm_smul, norm_mul, norm_cI, one_mul, norm_algebraMap, norm_one,
      mul_one, hi.norm_ω]
    exact hr.velocity_tail hi hx hz

lemma f_tail (hi : i.isK) (hx : x ∈ slab.dom)
    (hz : Real.exp (0.1 * Ex.b) < ‖x.2‖) : ‖r.f i x‖ ≤ kTail := by
  have h := hr.red_tail hi hx hz
  rw [red_apply] at h
  split at h
  case isFalse => exact h
  rename_i hm
  rw [TrigonometricField.smul_apply, norm_smul, norm_inv,
    Label.cr, ite_eq_left ⟨hi, hm⟩, norm_algebraMap, norm_one,
    mul_one, inv_mul_le_iff₀ (by tfast)] at h
  have hd : ‖(cI * w.κ i) • r.f i x‖ ≤ ‖K‖ * kTail := by
    refine um_pass ?_ h
    rw [norm_sub_rev, ← TrigonometricField.smul_apply, ← TrigonometricField.sub_apply]
    refine (TrigonometricField.norm_apply_le ..).trans ((hr.good_f.macro.z i).norm_dz_sub.trans ?_)
    exact (mul_le_mul w.zMax_le ((Pack.norm_apply_le ..).trans hr.norm_f)
      (norm_nonneg _) zero_le_one).trans (by tfast)
  rw [norm_smul, norm_mul, norm_cI, one_mul, norm_algebraMap, norm_one, mul_one,
    w.norm_κ_eq hi.not_low, hi.norm_k] at hd
  exact le_of_mul_le_mul_left hd (by tfast)

end Graph.Tested

end

end HarmonicTransfer.Rectification

end

end OAI.MathematicalPhysics.NavierStokes
