module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Binding
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AxialFourierMultipliers
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.Glue
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Dispersion multipliers and their convolution kernels

The kernels and cost estimates are constructed first, then the operators
and their action on packets. Kernel range is finite, of radius `X`; this is also the natural scale
of the impulse response for the critical labels. There we prove Lipschitz
estimates and check the normalization by our shape model.
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.AsymptoticField.FourierTransform
open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Binding.Construction

section
open Analysis.AsymptoticField Label Dispersion Set Filter Topology

variable [Scale] {l : Label} {ξ : 𝓡}

abbrev carrier (l) := TL.k0 (tl l)

def taper (e : ℝ) (l : Label) (ξ : 𝓡) := ccut (cpowN e) (ξ - carrier l)

lemma regular_taper (e l) : Regular (taper e l) :=
  (regular_ccut _).after (RegularOn.id.sub (.const _))

lemma taper_one {e} (h : ‖ξ - carrier l‖ < Real.exp e) : taper e l ξ = 1 :=
  ccut_eq_one_of_lt (cpowN_pos _) (by rwa [norm_cpowN])

lemma taper_small {e} (h : taper e l ξ ≠ 0) : ‖ξ - carrier l‖ ≤ Real.exp e :=
  le_of_not_gt fun h' => h (ccut_eq_zero_of_lt (cpowN_pos _) (by rwa [norm_cpowN]))

abbrev cut := taper (Ex.kd / 4)

lemma jet_cut (l ξ) : JetBound zone (cut l) ξ 1 :=
  (cjet_ccut_of_le (cpowN_pos _)
    (by tfast) _).comp ((PositiveOrderJetBound.id_box _ (norm_nonneg rho)).sub_const _)

lemma cut_short (h : ξ ∉ band l) : cut l ξ = 0 :=
  by_contradiction fun hn => h ((taper_small hn).trans (by tfast))

lemma cut_one (h : ‖ξ - k l‖ ≤ 1) : cut l ξ = 1 :=
  taper_one ((um_trans h (k_offset l)).trans_lt (by tfast))

lemma regular_product {f : 𝓡 → 𝓒} (hf : RegularOn f (band l)) :
    Regular (fun ξ => cut l ξ • f ξ) := by
  have hm := regular_taper (Ex.kd / 2) l
  apply regularOn_split_mask uniqueDiffOn_univ hm.ni hm.diff.continuousOn
  · exact ((regular_taper _ l).mono (subset_univ _)).smul (hf.mono fun _ h => taper_small h.2)
  · refine (RegularOn.const 0).congr fun ξ h => ?_
    have e : cut l ξ = 0 :=
      by_contradiction fun hn => h.2 (taper_one ((taper_small hn).trans_lt (by tfast)))
    rw [e, zero_smul]

variable [Capacity] [Dispersion.Data]

/-- Uncut multiplier; `true` designates the inverse. -/
def full : Bool → Label → 𝓡 → 𝓒
  | false, l, ξ => symb l ξ
  | true, l, ξ => (symb l ξ)⁻¹

open Classical in
/-- Cut off around the carrier, and project to K labels. -/
def freq (b : Bool) (l : Label) : 𝓡 → 𝓒 :=
  if isK l then (fun ξ => cut l ξ • full b l ξ) else 0

lemma freq_eq (b) (hl : isK l) :
    freq b l = fun ξ => cut l ξ • full b l ξ := ite_eq_left hl

lemma freq_zero (b) (hl : ¬ isK l) : freq b l = 0 := ite_eq_right hl

lemma freq_short (b) (h : ξ ∉ band l) : freq b l ξ = 0 := by
  by_cases hl : isK l
  · simp only [freq_eq b hl, cut_short h, zero_smul]
  · rw [freq_zero b hl]; rfl

lemma shift_short (b l) : Short (fun q => freq b l (k l + q)) margin :=
  fun _ h => freq_short b (mt band_k_add.mp h.not_ge)

lemma freq_le (b) (hl : isK l) (ξ) : ‖freq b l ξ‖ ≤ ‖full b l ξ‖ := by
  rw [freq_eq b hl, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (jet_cut l ξ).norm

lemma freq_one (b) (hl : isK l) (h : ‖ξ - k l‖ ≤ 1) : freq b l ξ = full b l ξ := by
  simp only [freq_eq b hl, cut_one h, one_smul]

variable [Dispersion.Law]

lemma nonzero (hl : isK l) (h : ξ ∈ band l) : symb l ξ ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by tfast) ((Dispersion.Law.bounds hl).lower h))

lemma freq_same (b) {l'} (he : tl l = tl l') (hm : |m l| = |m l'|) :
    freq b l = freq b l' := by
  have he' : isK l ↔ isK l' := by rw [isK, isK, he]
  by_cases hl : isK l
  · cases b <;> simp only [freq_eq _ hl, freq_eq _ (he'.mp hl), full,
      Law.same hl he hm, cut, taper, carrier, he]
  · rw [freq_zero _ hl, freq_zero _ (he'.not.mp hl)]

lemma freq_neg (b l ξ) : freq b (-l) (-ξ) = star (freq b l ξ) := by
  by_cases hl : isK l
  · have hc : cut (-l) (-ξ) = cut l ξ := by
      rw [cut, taper, taper, carrier, map_neg, map_neg, neg_sub_neg,
        ← neg_sub, ccut_neg]
    rw [freq_eq _ (by simpa using hl), freq_eq _ hl]
    dsimp only
    rw [hc, star_smul, star_trivial]
    cases b
    · rw [full, full, Law.symb_neg hl]
    · rw [full, full, Law.symb_neg hl, star_inv₀]
  · rw [freq_zero _ (by simpa using hl), freq_zero _ hl]
    rw [Pi.zero_apply, Pi.zero_apply, star_zero]

omit [Dispersion.Law] in
private lemma taper_jet (b l ξ) {A : ℝ} (hA : 0 ≤ A) {P} (hP : P ⊆ zone)
    (hj : isK l → ξ ∈ band l → JetBound P (full b l) ξ A) :
    JetBound P (freq b l) ξ A := by
  have h0 : JetBound P (fun _ => (0 : 𝓒)) ξ A := JetBound.zero hA
  by_cases hl : isK l
  · by_cases h : ξ ∈ band l
    · rw [freq_eq b hl]
      exact ((jet_cut l ξ).mono_set hP).smul_one_left (hj hl h)
    · have hn : IsOpen (band l)ᶜ := (band_clopen l).isClosed.isOpen_compl
      apply h0.congr
      filter_upwards [hn.mem_nhds h] with ξ h using freq_short b h
  · rw [freq_zero b hl]
    exact h0

lemma freq_jet (l ξ) : JetBound zone (freq false l) ξ 1 :=
  taper_jet _ _ _ zero_le_one (subset_refl _) fun hl h => (Dispersion.Law.bounds hl).forward_jet h

omit [Capacity] [Dispersion.Data] [Dispersion.Law] in
lemma band_box {f} {d} (hd : 0 < d) :
    FourierTransform.Band f d ↔ ∃ A, ∀ x, JetBound {v | ‖v‖ ≤ d⁻¹} f x A := by
  unfold FourierTransform.Band
  simp only [← le_div_iff₀ hd, one_div]

omit [Capacity] [Dispersion.Data] [Dispersion.Law] in
lemma band_zone {f} (h : ∀ x, JetBound zone f x 1) : FourierTransform.Band f ‖rho‖⁻¹ := by
  rw [band_box (by tfast), inv_inv]; exact ⟨_, h⟩

lemma freq_band (b l) : FourierTransform.Band (freq b l) ‖X‖ := by
  cases b
  · exact (band_zone (freq_jet l)).mono (by tfast)
  · have hs : {v | ‖v‖ ≤ ‖X‖⁻¹} ⊆ zone := fun _ hv => le_trans hv (by tfast : ‖X‖⁻¹ ≤ ‖rho‖)
    rw [band_box (by tfast)]
    refine ⟨‖delta‖⁻¹, fun ξ => taper_jet _ _ _ (by tfast) hs ?_⟩
    intro hl h
    have hb := Dispersion.Law.bounds hl
    exact ((hb.jet h).inv (nonzero hl h) le_rfl).mono
      (inv_anti₀ (by tfast) (hb.lower h))

lemma freq_test (b l) : Test (freq b l) := by
  refine ⟨?_, ⟨max ‖carrier l‖ margin, ?_⟩, ⟨_, freq_band b l⟩⟩
  · by_cases hl : isK l
    · rw [freq_eq b hl]
      apply regular_product
      have h := (Dispersion.Law.bounds hl).reg
      cases b
      · exact h
      · exact h.inv fun _ => nonzero hl
    · rw [freq_zero b hl]
      exact RegularOn.const _
  · intro ξ h
    exact freq_short b fun he => h.not_ge
      (um_stay (le_max_left ..) (le_max_of_le_right he))

lemma kernel_short (b l) : Short (icft (freq b l)) ‖X‖ :=
  (freq_band b l).short_icft (freq_test b l) (norm_nonneg _)

/-! ## Rough kernel costs -/

/-- Bound on the kernel times its support length: a multiplier cost. -/
def Cost (b : Bool) (l : Label) (P : ℝ) : Prop :=
  ∀ z, ‖icft (freq b l) z‖ ≤ P / ‖X‖

omit [Capacity] [Dispersion.Data] [Dispersion.Law] in
lemma weighted_one {f : 𝓡 → 𝓒} {d} (hs : Short f d) (hd : 0 ≤ d)
    (h : ∀ y, ‖f y‖ ≤ 1) : ∀ y, ‖y‖ * ‖f y‖ ≤ d := by
  simpa only [mul_one] using weighted_short hs hd (fun y _ => h y)

private lemma rough (b l) {P} (hp : 0 ≤ P)
    (h : isK l → ∀ ξ ∈ band l, ‖full b l ξ‖ ≤ P) :
    Cost b l (P * Real.exp (2*Ex.b)) := by
  have hf : ∀ ξ ∈ band l, ‖freq b l ξ‖ ≤ P := by
    intro ξ hξ
    by_cases hl : isK l
    · exact (freq_le b hl ξ).trans (h hl ξ hξ)
    · rw [freq_zero b hl, Pi.zero_apply, norm_zero]; exact hp
  intro z
  have ht := freq_test b l
  have hu := norm_icft_le (ht.shift (k l)).whole
    (weighted_short (shift_short ..) margin_pos.le (fun _ hq => hf _ (band_k_add.mpr hq))) z
  rw [icft_shift ht.whole, norm_mul, norm_wave, one_mul] at hu
  rw [mul_div_assoc]
  exact hu.trans (by rw [mul_comm margin]; exact mul_le_mul_of_nonneg_left (by tfast) hp)

lemma cost_forward (l) : Cost false l (Real.exp (2*Ex.b)) := by
  rw [← one_mul (Real.exp _)]
  exact rough _ l zero_le_one fun hl _ h => ((Dispersion.Law.bounds hl).forward_jet h).norm

lemma cost_regular (h : ¬trios.Critical l) : Cost true l (Real.exp (2*Ex.b)) := by
  rw [← one_mul (Real.exp _)]
  exact rough _ l zero_le_one fun hl _ h' => by
    rw [full, norm_inv, (Dispersion.Law.bounds hl).regular h' h, inv_one]

lemma cost_unselected (h : ¬trios.Selected l) :
    Cost true l (‖K‖^2 * Real.exp (2*Ex.b)) := by
  apply rough _ _ (sq_nonneg _)
  intro hl ξ hξ
  rw [full, norm_inv]
  exact (inv_anti₀ (by tfast) ((Dispersion.Law.bounds hl).unselected hξ h)).trans (by tfast)

/-! ## Kernel profile at selected labels

After demodulation and scaling, the kernel's transform `bell`
has the estimates of a peak on inverse-X scale with quadratic tails,
and its integral may be computed with precise normalization.
-/

abbrev ℓ := trios.primary

omit [Dispersion.Law] [Dispersion.Data] [Scale] in
lemma isK_ℓ (i) : isK (ℓ i) :=
  FrequencyGraph.Active.isK (.inl ⟨i, .inl rfl⟩)

def gain (i : trios.Idx) : 𝓒 := trios.diag i * (delta*X : 𝓡)

def bell (i : trios.Idx) : 𝓡 → 𝓒 :=
  gain i • fun q => freq true (ℓ i) (k (ℓ i) + q)

/-- After demodulation and scaling, this is the inverse multiplier kernel;
on a spinning index it varies slowly, near 1 on the source scale. -/
def ring (i : trios.Idx) : 𝓡 → 𝓒 := icft (bell i)

lemma bell_test (i) : Test (bell i) :=
  ((freq_test true (ℓ i)).shift _).smul _

omit [Dispersion.Law] in
lemma bell_short (i) : Short (bell i) margin := (shift_short ..).smul _

variable {i : trios.Idx} {q : 𝓡}

omit [Dispersion.Law] in
lemma bell_eq (i) (h : q ∈ zone) :
    bell i q = gain i * (crit i q)⁻¹ := by
  have h' : ‖q‖ ≤ 1 := le_trans h (by tfast)
  change gain i * freq true (ℓ i) (k (ℓ i) + q) = _
  rw [freq_one true (isK_ℓ i) (by simpa)]
  rfl

omit [Dispersion.Law] [Dispersion.Data] in
lemma norm_gain (i) : ‖gain i‖ = ‖delta‖ * ‖X‖ := by
  rw [gain, norm_mul, trios.norm_diag, one_mul, norm_algebraMap', norm_mul]

private lemma weight_decay (q) : (max 1 ‖X*q‖)^2 ≤ decay q :=
  pow_le_pow_right₀ (le_max_left ..) (show 2 ≤ n by
    have hd := Law.degree
    unfold n; omega)

lemma bell_inner (hi : trios.Spin i) (h : q ∈ zone) :
    ‖bell i q‖ = ‖X‖ / decay q := by
  rw [bell_eq i h, norm_mul, norm_inv, norm_gain, (Law.shape hi).norm_crit h]
  trop [Law.decay_one q]

private lemma bell_tail (hi : trios.Spin i) (q) :
    (max 1 ‖X*q‖)^2 * ‖bell i q‖ ≤ ‖X‖ := by
  rcases lt_or_ge margin ‖q‖ with h | h
  · rw [bell_short i h, norm_zero, mul_zero]
    exact norm_nonneg _
  by_cases hz : q ∈ zone
  · rw [bell_inner hi hz]
    trop [weight_decay q, Law.decay_one q]
  have hf := freq_le true (isK_ℓ i) (k (ℓ i) + q)
  change ‖_‖ ≤ ‖(crit i q)⁻¹‖ at hf
  rw [norm_inv, (Law.shape hi).unit_far hz h, inv_one] at hf
  change _ * ‖gain i * freq true (ℓ i) (k (ℓ i) + q)‖ ≤ _
  unfold margin at h
  trop [norm_gain i, hf, h]

lemma bell_moment (hi : trios.Spin i) (q) : ‖q‖ * ‖bell i q‖ ≤ 1 := by
  trop [bell_tail hi q]

lemma ringing (hi : trios.Spin i) (z) : ‖ring i z‖ ≤ 1 :=
  norm_icft_le (bell_test i).whole (bell_moment hi) z

lemma ring_lip (hi : trios.Spin i) (z y) :
    ‖ring i z - ring i y‖ ≤ ‖z - y‖ / ‖X‖ := by
  have hf := bell_test i
  refine hf.icft.reg.step_to isOpen_univ (fun _ _ => trivial) fun _ _ => ?_
  rw [dirDerivWithin_icft hf.whole]
  apply norm_icft_le
  · exact hf.whole.mul_left ((NearlyInternalOn.const _).mul NearlyInternalOn.id.ofReal)
  · intro q
    trop [bell_tail hi q]

lemma hat_lip (hi : trios.Spin i) (q) : ‖hat i q - 1‖ ≤ ‖C*q‖ := by
  have hs := Law.shape hi
  rw [← hs.hat_zero]
  refine (hs.regular_hat.lip_of_cjet (A := 1) isOpen_univ (fun _ _ => trivial)
    (show 0 < ‖rho‖ by tfast) (fun x _ => ?_)).trans ?_
  · rw [← um_box_eq]; exact hs.jet_hat x
  · rw [sub_zero]; trop []

/-- Compare inverse with the model. The tails do this except very near center,
where the pulse window is close to one and synchronization applies. -/
private lemma compare (hi : trios.Spin i) (q) :
    ‖q‖ * ‖bell i q - X * (model i q : 𝓒)‖ ≤ ‖C‖ / ‖X‖ := by
  have hs := Law.shape hi
  have hd := weight_decay q
  have hb := bell_tail hi q
  rcases lt_or_ge ‖C*q‖ 1 with h | h
  · have hz : q ∈ zone := mem_zone.mpr h.le
    have he : bell i q * hat i q = X * sync i q := by
      rw [bell_eq i hz, sync, gain, map_mul, div_eq_mul_inv]
      ac_rfl
    have he' : bell i q - X * (model i q : 𝓒) =
        X * (sync i q - model i q) - bell i q * (hat i q - 1) := by
      rw [mul_sub, ← he, mul_sub, mul_one]
      abel
    rw [he']
    have herr := hs.error q (col_abs_lt (by norm_num) (by trop [h])).le
    trop [hb, hd, herr, FrequencyGraph.norm_breaker_lt, hat_lip hi q]
  · trop [hb, hd, h, hs.norm_model q]

/-- Kernel normalization. Evaluate both integrals on the finite normalization interval;
the error costs only a pointwise weighted sup. -/
lemma ring_zero (hi : trios.Spin i) :
    ‖ring i 0 - 1‖ ≤ ‖C‖ / ‖X‖ := by
  have hs := Law.shape hi
  let r := breadth i*emissionTimescale/X
  have hr : 0 < r := div_pos (mul_pos hs.breadth_pos (cpowN_pos _)) (cpowN_pos _)
  have hr' : margin < ‖r‖ := by unfold r; rw [norm_div, norm_mul, hs.norm_breadth]; tfast
  let L := ContinuousLinearMap.toSpanSingleton 𝓡 (X : 𝓒)
  have hL (x) : L x = X * (x : 𝓒) := by
    change x • (X : 𝓒) = _
    rw [Algebra.smul_def, mul_comm]
  have hm := hs.regular_model.ni.mono (subset_univ (uIcc (-r) r))
  have hb := (bell_test i).whole
  have ht : ‖((2 * cpi : 𝓡) : 𝓒)‖ = 1 := norm_coe_two_mul_cpi
  have ht' : 2 * cpi = (fixed (2 * Real.pi) : 𝓡) := by rw [cpi, fixed_mul, fixed_ofNat]
  rw [ring, icft, cft, div_sub_one (norm_ne_zero_iff.mp (ht.trans_ne one_ne_zero)),
    norm_div, ht, div_one, ht', ← hs.mass, map_mul, ← hL, ← intervalIntegral_clm hm L]
  simp only [neg_zero, zero_mul, wave_zero, one_mul]
  rw [hb.eq_intervalIntegral (bell_short i) hr hr', ← intervalIntegral_sub hb.on (hm.clm L)]
  apply norm_intervalIntegral_le_of_center (hb.on.sub (hm.clm L)) 0
  intro q _
  simpa only [sub_zero, hL] using compare hi q

lemma cost_primary (hi : trios.Spin i) : Cost true (ℓ i) ‖delta‖⁻¹ := by
  intro z
  have ht := freq_test true (ℓ i)
  have h := ringing hi z
  rw [ring, bell, icft_smul (ht.shift _).whole, Pi.smul_apply,
    icft_shift ht.whole, norm_smul, norm_gain, norm_mul, norm_wave, one_mul] at h
  trop [h]

lemma cost_inverse (l) : Cost true l ‖delta‖⁻¹ := by
  intro z
  by_cases h : trios.Selected l
  · obtain ⟨i, hi, he, hm⟩ := h
    rcases he with he | he
    · rw [freq_same true (l' := ℓ i) he hm]
      exact cost_primary hi z
    · have hm' : |m l| = |m (-ℓ i)| := by rw [map_neg, abs_neg]; exact hm
      have he' : tl l = tl (-ℓ i) := by rw [map_neg]; exact he
      have hf : freq true (-ℓ i) = fun ξ => star (freq true (ℓ i) (-ξ)) :=
        funext fun ξ => by simpa only [neg_neg] using freq_neg true (ℓ i) (-ξ)
      rw [freq_same true he' hm', hf, icft_conj_reflect (freq_test _ _).whole,
        Pi.star_apply, norm_star]
      exact cost_primary hi z
  · exact (cost_unselected h z).trans (by tfast)

end

/-!
## Operator bounds, localization and inversion

We always use multipliers in physical space, via the cut-off kernels,
so that we can input arbitrary slab fields in estimates and
Lipschitz calculations. On the pulses these actions agree exactly
with the uncut symbols. Inversion, support properties and
preservation of envelope rates thus work simultaneously.
-/

open Analysis.AsymptoticField Axial Label
open scoped FastPack

variable [Scale] [Capacity] [Dispersion.Data] [Dispersion.Law]

variable {b : Bool} {l : Label} {t : 𝓡} {u : TrigonometricField slab} {M : ℝ}

omit [Capacity] [Dispersion.Data] [Dispersion.Law] in
private lemma safe {m} (hm : Test m) {d Q} (hd : 0 ≤ d)
    (hs : Short (icft m) d) (h : ∀ y, ‖icft m y‖ ≤ Q) : Safe m (d * Q) where
  test := hm
  bound := weighted_short hs hd (fun y _ => h y)

lemma Cost.safe {Q} (h : Cost b l Q) : Safe (freq b l) Q := by
  have hb := Construction.safe (freq_test ..) (norm_nonneg _) (kernel_short b l) h
  rwa [mul_div_cancel₀ _ (by tfast : ‖X‖ ≠ 0)] at hb

lemma crude (b l) : Cost b l ‖delta‖⁻¹ := by
  cases b
  · exact fun z => (cost_forward l z).trans (by tfast)
  · exact cost_inverse l

/-- `false`: forward; `true`: inverse. -/
def op (b : Bool) (l : Label) :
    TrigonometricField slab →L[𝓒] TrigonometricField slab := (crude b l).safe.clm

lemma op_apply (b l u) (ht : t ∈ timeTile.dom) (z) :
    op b l u (t, z) = cmul (freq b l) (line t u) z :=
  congrFun ((crude b l).safe.line_clm u ht) z

lemma line_op (b l u) (ht : t ∈ timeTile.dom) :
    line t (op b l u) = cmul (freq b l) (line t u) :=
  funext (op_apply b l u ht)

/-- In envelope coordinates we have the multiplier with shifted symbol. -/
lemma line_shift (b l i u) (ht : t ∈ timeTile.dom) :
    line t (demod i (op b l u)) = cmul (fun ξ => freq b l (k i + ξ)) (line t (demod i u)) := by
  have he (v) : line t (demod i v) =
      fun z => wave (-(k i*z)) * (wave (ω i * t) • line t v) z := funext fun z => by
    rw [line, demod_apply _ _ ⟨ht, trivial⟩, neg_mul]; rfl
  rw [he, he, line_op _ _ _ ht, ← cmul_smul (freq_test ..) (regular_line ht u)]
  exact cmul_demod (freq_test ..) ((RegularOn.const _).mul (regular_line ht u)) _

lemma rate_op (b l) {i r v}
    (h : TrigonometricField.Rate v (fun _ => r) (demod i u)) :
    TrigonometricField.Rate v (fun _ => r) (demod i (op b l u)) := by
  have hs := (crude b l).safe
  have hs' : Safe (fun ξ => freq b l (k i + ξ)) ‖delta‖⁻¹ := by
    refine ⟨hs.test.shift _, fun y => ?_⟩
    rw [icft_shift hs.test.whole, norm_mul, norm_wave, one_mul]
    exact hs.bound y
  have he : demod i (op b l u) = hs'.clm (demod i u) :=
    TrigonometricField.ext fun _ hx => congrFun
      ((line_shift _ _ _ _ hx.1).trans (hs'.line_clm _ hx.1).symm) _
  rw [he]
  exact h.map_const _ _ (fun _ => hs'.pd_clm _ v)

lemma Cost.bound {Q} (h : Cost b l Q) (ht : t ∈ timeTile.dom)
    (hu : ∀ z, ‖u (t, z)‖ ≤ M) (z) : ‖op b l u (t, z)‖ ≤ Q * M := by
  rw [op_apply _ _ _ ht]
  exact h.safe.norm_cmul (regular_line ht u) hu z

lemma local_op (b l) {z} (ht : t ∈ timeTile.dom)
    (hu : ∀ y, ‖y - z‖ ≤ ‖X‖ → u (t, y) = 0) : op b l u (t, z) = 0 := by
  rw [op_apply _ _ _ ht, cmul, cconv, ← whole_zero (Y := 𝓒)]
  congr 1
  funext y
  rcases le_or_gt ‖y‖ ‖X‖ with hy | hy
  · have h : line t u (z - y) = 0 := hu _ (by simpa using hy)
    rw [h, mul_zero]
  · rw [kernel_short b l hy, zero_mul]

lemma op_zero (b) (hl : ¬ isK l) (u) : op b l u = 0 := by
  refine TrigonometricField.ext fun ⟨t, z⟩ h => ?_
  rw [op_apply _ _ _ h.1, freq_zero b hl, zero_cmul]
  rfl

lemma move (b) : Moves (op b) where
  same he hm := ContinuousLinearMap.ext fun u => TrigonometricField.ext fun ⟨t, z⟩ h => by
    rw [op_apply _ _ _ h.1, op_apply _ _ _ h.1, freq_same _ he hm]
  time_mul l a u := (crude b l).safe.clm_fst_mul a u
  star l u := (crude b (-l)).safe.clm_star (crude b l).safe (fun _ => by rw [freq_neg, star_star]) u
  localizes l := local_op b l
  zrate l := fun h => (demod_z_iff ..).mp (rate_op b l ((demod_z_iff ..).mpr h))
  pulse l := fun h => ⟨rate_op b l h.t, rate_op b l h.z, fun ht hz => by
    rw [demod_eq_zero]
    exact local_op b l ht fun y hy => h.short_demod ht (by trop [hy, hz])⟩

variable {w : Width}

/-! ## Inversion and sharper bounds -/

lemma cft_op (b) (hl : isK l) (hu : Pulse w (demod l u))
    (ht : t ∈ timeTile.dom) (ξ) :
    cft (line t (op b l u)) ξ = full b l ξ * cft (line t u) ξ := by
  have h : KTest w (k l) (line t u) := hu.kTest_of_demod ht
  rw [line_op _ _ _ ht, cft_cmul (freq_test ..) h.test.whole, Pi.mul_apply]
  rcases le_or_gt ‖ξ - k l‖ w.zMax with he | he
  · rw [freq_one _ hl (he.trans w.zMax_le)]
  · rw [h.spec he, mul_zero, mul_zero]

lemma reciprocal (b : Bool) (hl : isK l) (hu : Pulse w (demod l u)) :
    op b l (op (!b) l u) = u := by
  have hv := (move (!b)).pulse l hu
  have hx := (move b).pulse l hv
  refine TrigonometricField.ext fun ⟨t, z⟩ h => congrFun (show line t _ = line t _ from ?_) z
  have ht : KTest w (k l) (line t u) := hu.kTest_of_demod h.1
  have hx' : Test (line t _) := (hx.kTest_of_demod h.1).test
  apply hx'.ext_cft ht.test
  funext ξ
  rw [cft_op _ hl hv h.1, cft_op _ hl hu h.1]
  rcases le_or_gt ‖ξ - k l‖ w.zMax with he | he
  · have hn := nonzero hl (Dispersion.band_k.mpr
      (he.trans (w.zMax_le.trans Dispersion.one_lt_margin.le)))
    cases b
    · exact mul_inv_cancel_left₀ hn _
    · exact inv_mul_cancel_left₀ hn _
  · rw [ht.spec he, mul_zero, mul_zero]

lemma cheap (ht : t ∈ timeTile.dom) (hu : ∀ z, ‖u (t, z)‖ ≤ M) (z)
    (hr : ¬trios.Resonant l) (hp : Pulse .narrow (demod l u)) :
    ‖op true l u (t, z)‖ ≤ Real.exp (2*Ex.b) * M := by
  have hm := (norm_nonneg _).trans (hu z)
  by_cases hl : isK l
  · apply ((move true).pulse l hp).kTest_of_demod ht |>.inv _ z
    intro ξ hξ
    change ‖cft (line t _) ξ‖ ≤ _
    rw [cft_op _ hl hp ht, norm_mul, full, norm_inv, (Dispersion.Law.bounds hl).narrow hξ hr,
      inv_one, one_mul]
    exact ((hp.kTest_of_demod ht).bound hu ξ).trans (mul_le_mul_of_nonneg_right (by tfast) hm)
  · rw [op_zero _ hl, TrigonometricField.zero_apply, norm_zero]; positivity

open Filter Topology in
omit [Capacity] [Dispersion.Data] [Dispersion.Law] in
/-- If the input bandwidth and symbol bandwidth are exactly reciprocal,
an order-zero size bound on the symbol gives no loss. Put on a slightly
larger frequency cutoff; then the resulting kernel bound times its
support length is nearly one. -/
private lemma dual_band {m f} (hm : Test m) (hf : Regular f)
    {d} (hd : 0 < d) (hb : FourierTransform.Band m d⁻¹) (hw : FourierTransform.Band f d)
    (h : ∀ ξ, ‖m ξ‖ ≤ 1) (hu : ∀ z, ‖f z‖ ≤ M) (z) :
    ‖cmul m f z‖ ≤ M := by
  have ht : Tendsto (fun r => d⁻¹ * r * M) (𝓝[>] d) (𝓝 M) := by
    have h0 : Tendsto (fun r => r) (𝓝[>] d) (𝓝 d) := nhdsWithin_le_nhds
    simpa [hd.ne'] using (h0.const_mul d⁻¹).mul_const M
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with r (hr : d < r)
  let L := cpowN (Real.log r)
  have hp : 0 < L := cpowN_pos _
  have hn : ‖L‖ = r := (norm_cpowN _).trans (Real.exp_log (hd.trans hr))
  have hc := hm.mul (test_ccut hp)
  have hcb := hb.mul ((band_ccut hp).mono (by rw [hn]; exact inv_anti₀ hd hr.le))
  rw [cmul_congr_of_band hm hc hf hw hd (fun ξ he => by
    rw [Pi.mul_apply]
    simp [ccut_eq_one_of_lt hp (hn.symm ▸ he.trans_lt hr)])]
  have hd' := (inv_pos.mpr hd).le
  refine (safe hc hd' (hcb.short_icft hc hd') (fun y => norm_icft_le hc.whole ?_ y)).norm_cmul hf hu z
  rw [← hn]
  refine weighted_one (((short_ccut hp).map (algebraMap _ _) (map_zero _)).mul_left _)
    (norm_nonneg _) fun ξ => ?_
  simp only [Pi.mul_apply, norm_mul, norm_algebraMap']
  exact ProductBound.le_one (h ξ) (norm_nonneg _) (cjet_ccut hp ξ).norm

lemma saturated (ht : t ∈ timeTile.dom) (hu : ∀ z, ‖u (t, z)‖ ≤ M) (z l i)
    (hr : TrigonometricField.Rate Frame.ez (fun _ => ‖rho‖) (TrigonometricField.zenv .narrow i u)) :
    ‖op false l u (t, z)‖ ≤ M := by
  rw [← norm_demod_apply i, show demod i _ (t, z) = line t _ z from rfl, line_shift _ _ _ _ ht]
  rw [← demod_z_iff] at hr
  refine dual_band ((freq_test ..).shift _) (regular_line ht _) (by tfast : 0 < ‖rho‖)
    ?_ (TrigonometricField.band_slice ht (by tfast) hr) (fun _ => (freq_jet l _).norm)
    (fun y => (norm_demod_apply i u (t, y)).trans_le (hu y)) z
  simpa only [norm_one, one_mul, add_comm _ (k i)] using
    (band_zone (freq_jet l)).comp_affine 1 (k i)

/-! ## Packet inverse -/

open Packet

/-- Inverse multiplier on packets. -/
def lift : Skt →L[𝓒] Skt :=
  Pack.diag (op true) (by tfast : 0 ≤ ‖delta‖⁻¹)
    (fun l u => TrigonometricField.norm_le fun x h =>
      (cost_inverse l).bound h.1 (fun _ => u.norm_apply_le _) x.2)

lemma lift_apply (p l) : lift p l = op true l (p l) := rfl

lemma lift_k (p) : kp (lift p) = lift p :=
  Pack.ext fun l => by
    rw [kp_apply, lift_apply]
    split
    · rfl
    · rw [op_zero _ ‹_›]

lemma lift_macro {p : Skt} (hp : Macro w p) : Macro w (lift p) := by
  apply macro_of_pulse
  · intro l
    rw [lift_apply]
    by_cases hl : isK l
    · exact (move true).pulse l (hp.pulse_demod hl)
    · rw [op_zero _ hl, map_zero]
      exact .zero
  · rintro rfl l t z ht he
    rw [lift_apply]
    by_cases hl : isK l
    · exact local_op _ _ ht fun y _ => hp.zero_k_era hl ⟨ht, trivial⟩ he
    · rw [op_zero _ hl]; rfl

lemma lift_good {p : Skt} (hp : Good w p) : Good w (lift p) := by
  refine ⟨lift_macro hp.macro, ?_, Pack.ext fun l => ?_⟩
  · exact fun l x hx he => local_op _ _ hx.1 fun y _ => hp.silent l _ ⟨hx.1, trivial⟩ he
  · rw [Pack.star_apply, lift_apply, lift_apply, ← (move true).star, neg_neg,
      ← Pack.star_apply, hp.real]

end HarmonicTransfer.Binding.Construction

end

end OAI.MathematicalPhysics.NavierStokes
