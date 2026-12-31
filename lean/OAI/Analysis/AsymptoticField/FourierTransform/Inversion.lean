module

public import OAI.Analysis.AsymptoticField.FourierTransform.Whole
public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Analysis.AsymptoticField.Point
import OAI.Analysis.AsymptoticField.ElemClog
import OAI.Analysis.AsymptoticField.Integer
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Derivative
import OAI.Analysis.AsymptoticField.RepOn.IntegralRep
import OAI.Analysis.AsymptoticField.ElemBasic
import OAI.Analysis.AsymptoticField.Growth
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform


open OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

noncomputable section

namespace FourierTransform
open Filter Set
open scoped Topology

variable [Scale]

@[expose] public section

variable {f g : 𝓡 → 𝓒} {d e R : ℝ}

theorem FT.cjet_wave (k x : 𝓡) :
    JetBound {v | ‖v‖ * ‖k‖ ≤ 1} (fun y => wave (k * y)) x 1 :=
  (AsymptoticField.cjet_wave (k * x)).comp_linear (k • ContinuousLinearMap.id 𝓡 𝓡) fun v hv => by
    change ‖k * v‖ ≤ 1
    rwa [mul_comm, norm_mul]

/-! Algebra of test functions. -/

theorem Band.mono (hf : Band f d) (h : d ≤ e) : Band f e := by
  obtain ⟨A, hA⟩ := hf
  exact ⟨A, fun x => (hA x).mono_set fun _ hv =>
    (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans hv⟩

namespace Band

theorem const (c : 𝓒) : Band (fun _ => c) d := ⟨_, fun _ => JetBound.const c⟩

theorem add (hf : Band f d) (hg : Band g d) : Band (f + g) d :=
  let ⟨_, h⟩ := hf
  let ⟨_, k⟩ := hg
  ⟨_, fun x => (h x).add (k x)⟩

theorem neg (hf : Band f d) : Band (-f) d :=
  let ⟨_, h⟩ := hf
  ⟨_, fun x => (h x).neg⟩

theorem sub (hf : Band f d) (hg : Band g d) : Band (f - g) d := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem mul (hf : Band f d) (hg : Band g d) : Band (f * g) d :=
  let ⟨_, h⟩ := hf
  let ⟨_, k⟩ := hg
  ⟨_, fun x => (h x).mul (k x)⟩

theorem wave_phase (k : 𝓡) : Band (fun x => wave (k * x)) ‖k‖ :=
  ⟨_, FT.cjet_wave k⟩

theorem star (hf : Band f d) : Band (star f) d :=
  let ⟨_, h⟩ := hf
  ⟨_, fun x => (h x).star⟩

theorem comp_affine (hf : Band f d) (a b : 𝓡) : Band (fun x => f (a * x + b)) (‖a‖ * d) := by
  obtain ⟨A, hj⟩ := hf
  simp only [add_comm _ b]
  refine ⟨A, fun _ => (hj _).comp_affine_one b a fun v hv => ?_⟩
  change ‖a * v‖ * d ≤ 1
  rw [mul_comm a, norm_mul, mul_assoc]
  exact hv

theorem reflect (hf : Band f d) : Band (fun x => f (-x)) d := by
  simpa using hf.comp_affine (-1) 0

theorem cd (hf : Band f d) (v : 𝓡) : Band (dirDerivWithin univ v f) d := by
  obtain ⟨A, hj⟩ := hf
  let B := max (‖v‖ * d) 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right ..)
  refine ⟨A * B, fun x => (hj x).dirDerivWithin_of_cost v hB fun c hc => ?_⟩
  change ‖c • v‖ * d ≤ 1
  rw [norm_smul, hc, mul_assoc, inv_mul_le_iff₀ hB, mul_one]
  exact le_max_left ..

end Band

theorem Test.exists_band_pos (hf : Test f) : ∃ d, 0 < d ∧ Band f d :=
  let ⟨d, h⟩ := hf.exists_band
  ⟨max d 1, zero_lt_one.trans_le (le_max_right ..), h.mono (le_max_left ..)⟩

theorem Test.whole (hf : Test f) : Whole f := ⟨hf.reg.ni, hf.exists_short⟩

theorem Test.zero : Test 0 :=
  ⟨RegularOn.const _, Whole.zero.exists_short, 0, Band.const _⟩

theorem Test.add (hf : Test f) (hg : Test g) : Test (f + g) := by
  obtain ⟨d, h⟩ := hf.exists_band
  obtain ⟨e, k⟩ := hg.exists_band
  exact ⟨hf.reg.add hg.reg, (hf.whole.add hg.whole).exists_short, max d e,
    (h.mono (le_max_left ..)).add (k.mono (le_max_right ..))⟩

theorem Test.neg (hf : Test f) : Test (-f) :=
  let ⟨_, h⟩ := hf.exists_band
  ⟨hf.reg.neg, hf.whole.neg.exists_short, _, h.neg⟩

theorem Test.sub (hf : Test f) (hg : Test g) : Test (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem Test.mul_of_band (hf : Test f) (hg : Regular g) (hb : Band g d) : Test (g * f) := by
  obtain ⟨e, h⟩ := hf.exists_band
  exact ⟨hg.mul hf.reg, (hf.whole.mul_left hg.ni).exists_short, max d e,
    (hb.mono (le_max_left ..)).mul (h.mono (le_max_right ..))⟩

theorem Test.mul (hf : Test f) (hg : Test g) : Test (f * g) :=
  let ⟨_, h⟩ := hf.exists_band
  hg.mul_of_band hf.reg h

theorem Test.smul (hf : Test f) (c : 𝓒) : Test (c • f) :=
  hf.mul_of_band (RegularOn.const _) (Band.const (d := 0) c)

theorem Test.const_mul (hf : Test f) (c : 𝓒) : Test (fun x => c * f x) := hf.smul c

theorem Test.star (hf : Test f) : Test (star f) :=
  let ⟨_, h⟩ := hf.exists_band
  ⟨hf.reg.star, hf.whole.star.exists_short, _, h.star⟩

theorem Test.cd (hf : Test f) (v : 𝓡) : Test (dirDerivWithin univ v f) :=
  let ⟨_, h⟩ := hf.exists_band
  let ⟨_, k⟩ := hf.exists_short
  ⟨hf.reg.cd uniqueDiffOn_univ _, ⟨_, k.cd v⟩, _, h.cd v⟩

theorem Test.comp_affine (hf : Test f) {a : 𝓡} (ha : a ≠ 0) (b : 𝓡) :
    Test (fun x => f (a * x + b)) :=
  let ⟨_, h⟩ := hf.exists_band
  ⟨hf.reg.after (((RegularOn.const _).mul RegularOn.id).add (RegularOn.const _)),
    (hf.whole.comp_affine ha b).exists_short, _, h.comp_affine a b⟩

theorem Test.reflect (hf : Test f) : Test (fun x => f (-x)) := by
  simpa using hf.comp_affine (neg_ne_zero.mpr one_ne_zero) 0

theorem Test.translate (hf : Test f) (s : 𝓡) : Test (fun x => f (x - s)) := by
  simpa [sub_eq_add_neg] using hf.comp_affine one_ne_zero (-s)

theorem Test.modulate (hf : Test f) (k : 𝓡) : Test (fun x => wave (k * x) * f x) :=
  hf.mul_of_band (((RegularOn.const _).mul RegularOn.id).wave) (Band.wave_phase k)

theorem Test.x_mul (hf : Test f) : Test (fun x => (x : 𝓒) * f x) := by
  obtain ⟨r, hr⟩ := hf.exists_short
  obtain ⟨d, hd, A, hj⟩ := hf.exists_band_pos
  have hs : Short (fun x => (x : 𝓒) * f x) r := hr.mul_left _
  refine ⟨RegularOn.id.ofReal.mul hf.reg, ⟨r, hs⟩, d, max r (1 / d) * A, fun x => ?_⟩
  rcases lt_or_ge r ‖x‖ with h | h
  · exact hs.cjet_of_lt h (mul_nonneg (le_max_of_le_right (by positivity)) (hj x).nonneg)
  · exact (JetBound.id (le_max_of_le_left h) (fun _ hv =>
      le_max_of_le_right ((le_div_iff₀ hd).mpr hv))).ofReal.mul (hj x)

/-! Elementary identities. -/

theorem Whole.modulate (hf : Whole f) (k : 𝓡) : Whole (fun x => wave (k * x) * f x) :=
  hf.mul_left (((NearlyInternalOn.const _).mul NearlyInternalOn.id).wave)

theorem cft_zero : cft 0 = 0 := by
  funext ξ
  simp only [cft, Pi.zero_apply, mul_zero, whole_zero]

theorem cft_add (hf : Whole f) (hg : Whole g) : cft (f + g) = cft f + cft g := by
  funext ξ
  simp only [cft, Pi.add_apply, mul_add]
  exact whole_add (hf.modulate _) (hg.modulate _)

theorem cft_neg (hf : Whole f) : cft (-f) = -cft f := by
  funext ξ
  simp only [cft, Pi.neg_apply, mul_neg]
  exact whole_neg (hf.modulate _)

theorem cft_sub (hf : Whole f) (hg : Whole g) : cft (f - g) = cft f - cft g := by
  rw [sub_eq_add_neg, sub_eq_add_neg, cft_add hf hg.neg, cft_neg hg]

theorem cft_smul (hf : Whole f) (c : 𝓒) : cft (c • f) = c • cft f := by
  funext ξ
  simp only [cft, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact whole_const_mul (hf.modulate _) c

theorem cft_star (hf : Whole f) (ξ : 𝓡) : cft (star f) ξ = star (cft f (-ξ)) := by
  rw [cft, cft, ← whole_star (hf.modulate _)]
  simp only [Pi.star_apply, star_mul', star_wave, neg_neg, neg_mul]

theorem cft_translate (hf : Whole f) (s ξ : 𝓡) :
    cft (fun x => f (x - s)) ξ = wave (-ξ * s) * cft f ξ := by
  rw [cft, cft, ← whole_const_mul (hf.modulate _),
    ← whole_translate ((hf.modulate _).const_mul _) s]
  refine congrArg whole (funext fun x => ?_)
  rw [← mul_assoc, ← wave_add, ← mul_add, add_sub_cancel]

theorem cft_modulate (f : 𝓡 → 𝓒) (k ξ : 𝓡) :
    cft (fun x => wave (k * x) * f x) ξ = cft f (ξ - k) := by
  simp only [cft, ← mul_assoc, ← wave_add, ← add_mul]
  rw [neg_sub, sub_eq_add_neg k, add_comm (-ξ) k]

theorem cft_dilate (hf : Whole f) {a : 𝓡} (ha : a ≠ 0) (ξ : 𝓡) :
    cft (fun x => f (a * x)) ξ = |a|⁻¹ • cft f (ξ / a) := by
  rw [cft, cft, ← whole_comp_affine (hf.modulate _) ha 0]
  refine congrArg whole (funext fun x => ?_)
  rw [add_zero, ← mul_assoc, neg_mul (ξ / a), div_mul_cancel₀ _ ha]

theorem cft_reflect (hf : Whole f) (ξ : 𝓡) :
    cft (fun x => f (-x)) ξ = cft f (-ξ) := by
  simpa [div_neg] using cft_dilate hf (neg_ne_zero.mpr one_ne_zero) ξ

theorem cft_apply_zero (f : 𝓡 → 𝓒) : cft f 0 = whole f := by simp [cft]

/-! Differentiation. -/

namespace FT

theorem flip (x ξ : 𝓡) : -x * ξ = -ξ * x := by
  rw [neg_mul, neg_mul, mul_comm]

theorem wave_dirDerivWithin (k v x : 𝓡) :
    dirDerivWithin univ v (fun y => wave (-k * y)) x = -cI * v * k * wave (-k * x) := by
  have h : RegularAt (fun y => -k * y) x := (RegularAt.const _).mul RegularAt.id
  rw [h.cdr.dirDerivWithin_wave, RegularAt.id.cdr.dirDerivWithin_const_mul, dirDerivWithin_id_univ,
    map_mul, map_neg, mul_comm (-_)]
  simp only [neg_mul, mul_neg, mul_assoc]

private theorem cft_cds (hf : Whole f) :
    Regular (cft f) ∧ ∀ vs ξ,
      Whole (fun x => f x * cds univ vs (fun y => wave (-x * y)) ξ) ∧
      cds univ vs (cft f) ξ = whole (fun x => f x * cds univ vs (fun y => wave (-x * y)) ξ) := by
  let G (ξ x : 𝓡) := f x * wave (-x * ξ)
  have hw : Regular (fun p : 𝓡 × 𝓡 => wave (-p.2 * p.1)) :=
    (RegularOn.id.snd.neg.mul RegularOn.id.fst).wave
  have hr (x : 𝓡) : Regular (fun y => wave (-x * y)) :=
    ((RegularOn.const _).mul RegularOn.id).wave
  have hd (vs) (ξ x) :
      cds univ vs (fun y => G y x) ξ = f x * cds univ vs (fun y => wave (-x * y)) ξ :=
    ((hr x).regAt univ_mem).cdr.cds_const_mul _ vs
  have hn (vs) : NearlyInternalOn (fun q => cds univ vs (fun y => G y q.2) q.1) (univ ×ˢ univ) := by
    rw [univ_prod_univ]
    exact ((hf.ni.after NearlyInternalOn.id.snd).mul
      (hw.sliceCds_left_open isOpen_univ vs).ni).congr fun _ _ => hd _ _ _
  obtain ⟨R, hs⟩ := hf.exists_short
  have hG (ξ) (_ : ξ ∈ univ) : Short (G ξ) R := hs.mul_right _
  obtain ⟨hrg, hcd⟩ := regularOn_whole isOpen_univ
    (fun x => (RegularOn.const _).mul (hr x)) hn hG
  have e : cft f = fun ξ => whole (G ξ) :=
    funext fun ξ => congrArg whole (funext fun x => by dsimp [G]; rw [flip, mul_comm])
  rw [e]
  refine ⟨hrg, fun vs ξ => ?_⟩
  rw [← show (fun x => cds univ vs (fun y => G y x) ξ) = _ from funext (hd vs ξ)]
  exact ⟨whole_cds_param isOpen_univ hG vs trivial (hn vs), hcd _ trivial vs⟩

end FT

theorem Whole.regular_cft (hf : Whole f) : Regular (cft f) := (FT.cft_cds hf).1

theorem dirDerivWithin_cft (hf : Whole f) (v : 𝓡) :
    dirDerivWithin univ v (cft f) = cft (fun x => -cI * v * x * f x) := by
  funext ξ
  refine ((FT.cft_cds hf).2 [v] ξ).2.trans (congrArg whole (funext fun x => ?_))
  rw [cds_singleton, FT.wave_dirDerivWithin, FT.flip,
    mul_comm (f x), mul_comm (-cI * _ * _), mul_assoc]

theorem cft_dirDerivWithin (hf : Regular f) (hs : Short f R) (v ξ : 𝓡) :
    cft (dirDerivWithin univ v f) ξ = cI * v * ξ * cft f ξ := by
  have hw : Regular (fun x => wave (-ξ * x)) := ((RegularOn.const _).mul RegularOn.id).wave
  have wf : Whole f := ⟨hf.ni, _, hs⟩
  rw [cft, whole_parts hf hs hw, cft, neg_eq_iff_eq_neg, ← neg_mul, ← neg_mul,
    ← neg_mul, ← whole_const_mul (wf.modulate _)]
  exact congrArg whole (funext fun x => by rw [FT.wave_dirDerivWithin, mul_assoc])

/-- Quantitative support-to-rate bound. -/
theorem Short.jetBound_cft (hs : Short f R) (hf : NearlyInternal f) {A : ℝ}
    (h : ∀ x, ‖x‖ * ‖f x‖ ≤ A) (ξ : 𝓡) :
    JetBound {v : 𝓡 | ‖v‖ * R ≤ 1} (cft f) ξ A := by
  have wf : Whole f := ⟨hf, _, hs⟩
  refine ⟨wf.regular_cft.regAt univ_mem, fun vs hv => ?_⟩
  obtain ⟨hw, e⟩ := (FT.cft_cds wf).2 vs ξ
  rw [e]
  refine norm_whole_le hw fun x => ?_
  have hfx : ‖f x * AsymptoticField.cds univ vs (fun y => wave (-x * y)) ξ‖ ≤ ‖f x‖ := by
    rcases lt_or_ge R ‖x‖ with hx | hx
    · rw [hs hx, zero_mul]
    · rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ((FT.cjet_wave (-x) ξ).bound vs ?_)
      rw [norm_neg]
      exact fun _ hm => (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans (hv _ hm)
  exact (mul_le_mul_of_nonneg_left hfx (norm_nonneg _)).trans (h x)

/-- Transform of a short function is band-limited with the same rate. -/
theorem Short.band_cft (hs : Short f R) (hf : NearlyInternal f) : Band (cft f) R := by
  have hw : Whole f := ⟨hf, _, hs⟩
  obtain ⟨_, ha⟩ := hw.bounded
  exact ⟨_, hs.jetBound_cft hf (hs.weighted_bound ha)⟩

/-- A finite rate becomes bounded support, by arbitrarily many integrations by
parts in a direction strictly dual to a frequency. -/
theorem Band.short_cft (h : Band f d) (hf : Test f) (hd : 0 ≤ d) : Short (cft f) d := by
  intro ξ hξ
  obtain ⟨δ, hd', hδ⟩ := exists_between hξ
  have hp := hd.trans_lt hd'
  obtain ⟨v, _, hv⟩ := exists_col_pos (one_div_pos.mpr hp)
  have hvd : ‖v‖ * d ≤ 1 := by
    rw [hv, div_mul_eq_mul_div, one_mul]
    exact (div_le_one hp).mpr hd'.le
  have hlarge : 1 < ‖v‖ * ‖ξ‖ := by
    rw [hv, div_mul_eq_mul_div, one_mul]
    exact (one_lt_div hp).mpr hδ
  obtain ⟨A, hj⟩ := h
  obtain ⟨r, hs⟩ := hf.exists_short
  have bound (n : ℕ) : (‖v‖ * ‖ξ‖) ^ n * ‖cft f ξ‖ ≤ max r 0 * A := by
    induction n generalizing f with
    | zero =>
      rw [pow_zero, one_mul]
      exact (hs.jetBound_cft hf.reg.ni (hs.weighted_bound fun x => (hj x).norm) ξ).norm
    | succ n ih =>
      have step := ih (hf.cd v) (fun x => (hj x).cd hvd) (hs.cd v)
      rw [cft_dirDerivWithin hf.reg hs, norm_mul, norm_mul, norm_mul, norm_cI,
        norm_algebraMap', norm_algebraMap', one_mul] at step
      rwa [pow_succ, mul_assoc]
  by_contra hn
  obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt (max r 0 * A / ‖cft f ξ‖) hlarge
  exact ((div_lt_iff₀ (norm_pos_iff.mpr hn)).mp hn').not_ge (bound n)

theorem Test.cft (hf : Test f) : Test (cft f) := by
  obtain ⟨d, hd, hb⟩ := hf.exists_band_pos
  obtain ⟨r, hr⟩ := hf.exists_short
  exact ⟨hf.whole.regular_cft, ⟨d, hb.short_cft hf hd.le⟩, r, hr.band_cft hf.reg.ni⟩

/-! Inverse transform has the same properties, via reflection. -/

namespace FT

/-- Inverse-transform normalization factor. -/
def κ : 𝓒 := ((2 * cpi : 𝓡) : 𝓒)⁻¹

theorem norm_κ : ‖κ‖ = 1 := by
  rw [κ, norm_inv, norm_coe_two_mul_cpi, inv_one]

theorem star_κ : star κ = κ := by
  rw [κ, star_inv₀, star_ofReal]

end FT

theorem icft_eq (f : 𝓡 → 𝓒) :
    icft f = fun x => FT.κ * cft f (-x) :=
  funext fun _ => (div_eq_mul_inv _ _).trans (mul_comm ..)

theorem Short.band_icft (hs : Short f R) (hf : NearlyInternal f) : Band (icft f) R := by
  rw [icft_eq]
  exact (Band.const _).mul (hs.band_cft hf).reflect

theorem Test.icft (hf : Test f) : Test (icft f) := by
  rw [icft_eq]
  exact hf.cft.reflect.const_mul _

theorem Band.short_icft (h : Band f d) (hf : Test f) (hd : 0 ≤ d) : Short (icft f) d := by
  rw [icft_eq]
  exact (h.short_cft hf hd).reflect.mul_left _

theorem icft_zero : icft 0 = 0 := by
  rw [icft_eq, cft_zero]
  exact funext fun _ => mul_zero _

theorem icft_add (hf : Whole f) (hg : Whole g) : icft (f + g) = icft f + icft g := by
  rw [icft_eq, icft_eq, icft_eq, cft_add hf hg]
  exact funext fun _ => mul_add ..

theorem icft_smul (hf : Whole f) (c : 𝓒) : icft (c • f) = c • icft f := by
  rw [icft_eq, icft_eq, cft_smul hf]
  exact funext fun _ => mul_left_comm ..

theorem dirDerivWithin_icft (hf : Whole f) (v : 𝓡) :
    dirDerivWithin univ v (icft f) = icft (fun x => cI * v * x * f x) := by
  have hr : Regular (fun x => cft f (-x)) := hf.regular_cft.after RegularOn.id.neg
  rw [icft_eq, icft_eq]
  funext ξ
  have h := dirDerivWithin_on_affine (cft f) 0 (-1) ξ v
  rw [← dirDerivWithin_smul_dir] at h
  simp only [neg_one_smul, zero_add] at h
  rw [(hr.regAt univ_mem).cdr.dirDerivWithin_const_mul, h, dirDerivWithin_cft hf]
  simp only [map_neg, neg_mul_neg]

theorem icft_dirDerivWithin (hf : Regular f) (hs : Short f R) (v ξ : 𝓡) :
    icft (dirDerivWithin univ v f) ξ = -cI * v * ξ * icft f ξ := by
  simp only [icft_eq]
  rw [cft_dirDerivWithin hf hs, mul_left_comm FT.κ]
  simp only [map_neg, mul_neg, neg_mul]

theorem norm_cft_le (hf : Whole f) {A : ℝ} (h : ∀ x, ‖x‖ * ‖f x‖ ≤ A) (ξ : 𝓡) :
    ‖cft f ξ‖ ≤ A :=
  let ⟨_, hs⟩ := hf.exists_short
  (hs.jetBound_cft hf.ni h ξ).norm

theorem norm_icft_le (hf : Whole f) {A : ℝ} (h : ∀ x, ‖x‖ * ‖f x‖ ≤ A) (ξ : 𝓡) :
    ‖icft f ξ‖ ≤ A := by
  simpa only [icft_eq, norm_mul, FT.norm_κ, one_mul] using norm_cft_le hf h (-ξ)

theorem whole_cft_mul (hf : Whole f) (hg : Whole g) :
    whole (fun x => cft f x * g x) = whole (fun x => f x * cft g x) := by
  obtain ⟨r, hr⟩ := hf.exists_short
  obtain ⟨s, hs⟩ := hg.exists_short
  let F (x y : 𝓡) := wave (-x * y) * f y * g x
  have hn : NearlyInternal (Function.uncurry F) :=
    ((NearlyInternalOn.id.fst.neg.mul NearlyInternalOn.id.snd).wave.mul
      (hf.ni.after NearlyInternalOn.id.snd)).mul
      (hg.ni.after NearlyInternalOn.id.fst)
  have hx (y) : Short (fun x => F x y) s := hs.mul_left _
  have hy (x) : Short (F x) r := (hr.mul_left _).mul_right _
  have he (x) : cft f x * g x = whole (F x) :=
    (whole_mul_const (hf.modulate _) _).symm
  rw [funext he, whole_swap hn hx hy]
  refine congrArg whole (funext fun y => ?_)
  rw [cft, ← whole_const_mul (hg.modulate _)]
  refine congrArg whole (funext fun x => ?_)
  dsimp [F]
  rw [FT.flip, mul_assoc, mul_left_comm]

end

/-!
## Proof of the Fourier inversion theorem

* The Gaussian and its transform are both short; here we simply transfer
  the classical formula (Gaussian tails outside a large interval are rapid).
* Pair the transform against a dilated Gaussian to prove inversion by
  the usual approximate identity argument. Passing to the limit is easy,
  since after rescaling we have nearly internal integrals over short ranges.
-/

local notation "τ" => (2 * cpi : 𝓡)

namespace GaussianCFT

open _root_.MeasureTheory
local notation "π" => Real.pi

/-! Classical Gaussian transform, with a tail estimate. -/

section
omit [Scale]

def g (x : ℝ) : ℂ := Real.exp (-π * x ^ 2)

def integrand (t x : ℝ) : ℂ :=
  Complex.exp ((-(2 * π * t) * x : ℝ) * Complex.I) * g x

theorem continuous_integrand (t) : Continuous (integrand t) := by
  unfold integrand g
  fun_prop

theorem norm_integrand (t x) : ‖integrand t x‖ = Real.exp (-π * x ^ 2) := by
  rw [integrand, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, g,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem gaussian (t : ℝ) : ∫ x, integrand t x = g t := by
  have e (x : ℝ) : Complex.exp (-↑π * (x : ℂ) ^ 2) = g x := by
    unfold g
    push_cast
    rfl
  have e' (x : ℝ) : -2 * π * x * t = -(2 * π * t) * x := by
    rw [mul_right_comm _ x t, neg_mul, neg_mul]
  have h := congrFun (fourier_gaussian_pi (b := 1) (by simp)) t
  rw [Real.fourier_real_eq_integral_exp_smul] at h
  simp only [smul_eq_mul, mul_one, Complex.one_cpow, div_one, one_mul, e, e'] at h
  exact h

def mass : ℝ := ∫ x : ℝ, Real.exp (-1 * x ^ 2)

theorem tail (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ‖g t - ∫ x in -r..r, integrand t x‖ ≤ Real.exp (-(r ^ 2)) * mass := by
  have hi : Integrable (integrand t) :=
    (integrable_exp_neg_mul_sq Real.pi_pos).mono'
      (continuous_integrand t).aestronglyMeasurable
      (Eventually.of_forall fun x => (norm_integrand t x).le)
  rw [intervalIntegral.integral_of_le ((neg_nonpos.mpr hr).trans hr), ← gaussian,
    ← integral_add_compl (s := Ioc (-r) r) measurableSet_Ioc hi, add_sub_cancel_left,
    mass, ← integral_const_mul]
  refine (norm_integral_le_of_norm_le
    (((integrable_exp_neg_mul_sq zero_lt_one).const_mul _).restrict) ?_).trans
      (setIntegral_le_integral ((integrable_exp_neg_mul_sq zero_lt_one).const_mul _)
        (Eventually.of_forall (fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)))
  filter_upwards [ae_restrict_mem measurableSet_Ioc.compl] with x hx
  have hx' : r ≤ |x| := by
    by_contra! h
    exact hx ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩
  have hx'' : r ^ 2 ≤ x ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hr hx' 2
  rw [norm_integrand, ← Real.exp_add, Real.exp_le_exp]
  calc
    _ ≤ -2 * x ^ 2 := mul_le_mul_of_nonneg_right (neg_le_neg Real.two_le_pi) (sq_nonneg _)
    _ = -(x ^ 2) + -1 * x ^ 2 := by ring
    _ ≤ _ := add_le_add_left (neg_le_neg hx'') _

end

/-! Transfer. -/

@[expose] public section

/-- The standard Gaussian with integral one. -/
def G (x : 𝓡) : 𝓡 := cexp (-cpi * x ^ 2)

theorem arg_le (x : 𝓡) : -cpi * x ^ 2 ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr cpi_pos.le) (sq_nonneg x)

theorem arg_ok (x : 𝓡) : ExpOK (-cpi * x ^ 2) := .of_nonpos (arg_le x)

theorem G_zero : G 0 = 1 := by simp [G]

theorem support_G {x : 𝓡} (h : G x ≠ 0) : |x| ≤ clogN := by
  obtain ⟨r, hr⟩ := (cexp_ne_zero_iff (arg_ok x)).mp h
  rw [neg_mul, neg_neg, clog_cpowN, clog_cpowN_one] at hr
  refine le_of_sq_le_sq ?_ clogN_pos.le
  rw [sq_abs, sq clogN]
  exact le_trans ((le_mul_of_one_le_left (sq_nonneg _) one_lt_cpi.le).trans hr)
    (mul_le_mul_of_nonneg_right (fixed_lt_clogN r).le clogN_pos.le)

theorem short_G : Short G 1 := by
  intro x hx
  by_contra h
  apply hx.not_ge
  simpa only [norm_abs_eq_norm, norm_clogN] using norm_mono (abs_nonneg x) (support_G h)

end

local notation "GC" => (fun x => (G x : 𝓒))

theorem represents_G {x : 𝓡} {y : RepresentativeSequence ℝ} (hy : Represents y x) :
    Represents (fun i => g (y i)) (G x : 𝓒) :=
  ((represents_cpi.neg.mul (hy.pow 2)).cexp (arg_ok _)).ofReal

theorem short_GC : Short GC 1 := short_G.map _ (map_zero _)

theorem whole_G : Whole GC :=
  ⟨⟨fun _ => g, fun _ _ _ hx => represents_G hx⟩, _, short_GC⟩

/-- Transfer of the Gaussian transform formula. Use representatives on an
interval larger than the support; the omitted tails are rapid. -/
public theorem cft_Gaussian (ξ : 𝓡) : cft GC (τ * ξ) = G ξ := by
  obtain ⟨a, ha, ha'⟩ := exists_col_pos_gt 1
  let r := reprSeq a
  let t := reprSeq ξ
  have hr : Represents r a := represents_reprSeq a
  have ht : Represents t ξ := represents_reprSeq ξ
  have tau : Represents (fun _ => 2 * π) τ := by
    simpa only [fixed_mul, fixed_ofNat, cpi] using represents_fixed (2 * π)
  rw [cft, (whole_G.modulate _).eq_intervalIntegral (short_GC.mul_left _) ha ha']
  have hp : RepOn (fun i => integrand (t i)) (fun x => wave (-(τ * ξ) * x) * (G x : 𝓒))
      (uIcc (-a) a) :=
    fun _ _ _ hx => (((tau.mul ht).neg.mul hx).wave).mul (represents_G hx)
  have hc := hp.intervalIntegral hr.neg hr
    (Eventually.of_forall fun _ => (continuous_integrand _).continuousOn)
  symm
  apply ((represents_G ht).eq_iff hc).mpr
  have hz : cexp (-(a ^ 2)) = 0 := by
    apply cexp_eq_zero (neg_lt_zero.mpr (pow_pos ha _))
    rw [norm_neg, norm_pow]
    exact one_lt_pow₀ ha' (by decide)
  have hd' := (hr.pow 2).neg.cexp (.of_nonpos (neg_nonpos.mpr (sq_nonneg _)))
  have hd : Rapid (fun i => Real.exp (-((r i) ^ 2)) * mass) :=
    (hd'.mul (represents_fixed mass)).zero_iff.mp
      (by rw [hz, zero_mul])
  apply hd.mono
  filter_upwards [Represents.zero.lt hr ha] with i hi
  exact (tail (t i) hi.le).trans (le_abs_self _)

theorem mass_G : whole GC = 1 := by
  simpa only [mul_zero, cft_apply_zero, G_zero, map_one] using cft_Gaussian (0 : 𝓡)

/-! Approximate identity. -/

variable {f : 𝓡 → 𝓒}

theorem pair (hf : Whole f) {a : 𝓡} (ha : 0 < a) :
    whole (fun ξ => cft f ξ * (G (a * ξ) : 𝓒)) =
      τ • whole (fun x => f (a * (τ * x)) * (G x : 𝓒)) := by
  have hk : Whole (fun ξ => (G (a * ξ) : 𝓒)) := by
    simpa only [add_zero] using whole_G.comp_affine ha.ne' 0
  rw [whole_cft_mul hf hk]
  have hw : Whole (fun x => f x * cft (fun ξ => (G (a * ξ) : 𝓒)) x) :=
    hf.mul_right hk.regular_cft.ni
  have hw' : Whole (fun x => f (a * (τ * x)) * (G x : 𝓒)) :=
    whole_G.mul_left (hf.ni.after ((NearlyInternalOn.const a).mul
      ((NearlyInternalOn.const τ).mul NearlyInternalOn.id)))
  have hp := mul_pos ha two_mul_cpi_pos
  have changeVar := whole_comp_affine hw hp.ne' 0
  rw [abs_of_pos hp, eq_inv_smul_iff₀ hp.ne'] at changeVar
  rw [← changeVar]
  simp only [add_zero, mul_assoc a, cft_dilate whole_G ha.ne',
    mul_div_cancel_left₀ _ ha.ne', cft_Gaussian, abs_of_pos ha, mul_smul_comm]
  rw [whole_smul hw', mul_comm a τ, mul_smul, smul_inv_smul₀ ha.ne']

theorem pair_limit (hf : Whole f) (hg : Whole (cft f)) :
    whole (cft f) = τ • f 0 := by
  obtain ⟨r, hs⟩ := hg.exists_short
  have h₁ : NearlyInternal (fun a => whole (fun ξ => cft f ξ * (G (a * ξ) : 𝓒))) := by
    refine NearlyInternalOn.whole ?_ (fun _ _ => hs.mul_right _)
    exact (hg.ni.after NearlyInternalOn.id.snd).mul
      (whole_G.ni.after (NearlyInternalOn.id.fst.mul NearlyInternalOn.id.snd))
  have h₂ : NearlyInternal (fun a => τ • whole (fun x => f (a * (τ * x)) * (G x : 𝓒))) := by
    refine (NearlyInternalOn.const _).smul
      (NearlyInternalOn.whole ?_ (fun _ _ => short_GC.mul_left _))
    exact (hf.ni.after (NearlyInternalOn.id.fst.mul
      ((NearlyInternalOn.const _).mul NearlyInternalOn.id.snd))).mul
      (whole_G.ni.after NearlyInternalOn.id.snd)
  have h₀ := tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[>] (0 : 𝓡))
    (continuousOn_univ.mp h₁.continuousOn).continuousWithinAt.tendsto
    (continuousOn_univ.mp h₂.continuousOn).continuousWithinAt.tendsto
    (by filter_upwards [self_mem_nhdsWithin] with a ha; exact pair hf ha)
  simpa only [zero_mul, G_zero, map_one, mul_one, whole_const_mul whole_G, mass_G] using h₀

end GaussianCFT

public section

variable {f g : 𝓡 → 𝓒}

/-- Fourier inversion, assuming both function and transform are whole-line integrable
(in particular nearly internal so continuous). -/
theorem Whole.icft_cft (hf : Whole f) (hg : Whole (cft f)) :
    icft (cft f) = f := by
  funext x
  have e : cft (fun z => f (z - -x)) = fun ξ => wave (x * ξ) * cft f ξ := by
    funext ξ
    rw [cft_translate hf, neg_mul_neg, mul_comm ξ]
  have hh := GaussianCFT.pair_limit (hf.translate (-x)) (by rw [e]; exact hg.modulate x)
  simp only [e, zero_sub, neg_neg] at hh
  rw [icft, cft, neg_neg, hh, Algebra.smul_def]
  have hn : (τ : 𝓒) ≠ 0 := (map_ne_zero _).mpr two_mul_cpi_pos.ne'
  exact mul_div_cancel_left₀ _ hn

/-! Inversion on test functions and characterization. -/

theorem Test.icft_cft (hf : Test f) : FourierTransform.icft (FourierTransform.cft f) = f :=
  Whole.icft_cft hf.whole hf.cft.whole

theorem Test.cft_icft (hf : Test f) : FourierTransform.cft (FourierTransform.icft f) = f := by
  let g := FourierTransform.cft f
  have hg : Whole g := hf.cft.whole
  have hf' : FourierTransform.icft f = FT.κ • (fun x => g (-x)) := icft_eq f
  rw [hf', cft_smul hg.reflect]
  calc
    _ = (fun x => FT.κ * FourierTransform.cft g (-x)) :=
      funext fun x => congrArg (FT.κ * ·) (cft_reflect hg x)
    _ = f := (icft_eq g).symm.trans hf.icft_cft

theorem Test.ext_cft (hf : Test f) (hg : Test g)
    (h : FourierTransform.cft f = FourierTransform.cft g) : f = g :=
  hf.icft_cft.symm.trans ((congrArg FourierTransform.icft h).trans hg.icft_cft)

theorem Test.band_iff (hf : Test f) {d : ℝ} (hd : 0 ≤ d) :
    Band f d ↔ Short (FourierTransform.cft f) d := by
  refine ⟨fun hb => hb.short_cft hf hd, fun hs => ?_⟩
  rw [← hf.icft_cft]
  exact hs.band_icft hf.cft.whole.ni

/-- A short nearly-internal function whose transform is short is automatically test. -/
theorem Whole.test_of_short_cft (hf : Whole f) {d : ℝ} (hs : Short (cft f) d) :
    Test f := by
  obtain ⟨r, hr⟩ := hf.exists_short
  have hg : Test (cft f) :=
    ⟨hf.regular_cft, ⟨d, hs⟩, r, hr.band_cft hf.ni⟩
  rw [← Whole.icft_cft hf hg.whole]
  exact hg.icft

end

end FourierTransform

end

end OAI.Analysis.AsymptoticField
