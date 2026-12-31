module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Binding
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Binding.Construction.DispersionKernel
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CarrierEstimatesAndLabelSeparation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Impulse approximation

Kernel estimates about a spinning line turn the interaction through
a short source into an approximate rank-one map. Here we construct
the short pulse, its bound state and associated test, and prove the
error bound.
-/

open OAI.Analysis.AsymptoticField OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.Binding.Construction

open Analysis.AsymptoticField Axial
open Label
open scoped FastPack

variable [Scale]

/-- A source profile on scale C, of total integral C. -/
private structure Tap (f : 𝓡 → 𝓒) : Prop where
  reg : Regular f
  short : Short f ‖C‖
  bound (z) : ‖f z‖ ≤ 1
  mass : whole f = C

/-- Average against a source, a norm-one functional depending only on the core. -/
def listen (f g : 𝓡 → 𝓒) := (C : 𝓒)⁻¹ * whole (f * g)

namespace Tap

variable {f g j : 𝓡 → 𝓒}

private lemma whole' (hf : Tap f) : Whole f := ⟨hf.reg.ni, _, hf.short⟩

private lemma conjugate (hf : Tap f) : Tap (star f) :=
  ⟨hf.reg.star, fun _ h => by rw [Pi.star_apply, hf.short h, star_zero],
    fun z => by rw [Pi.star_apply, norm_star]; exact hf.bound z,
    (whole_star hf.whole').trans (by rw [hf.mass, star_ofReal])⟩

private lemma listen_bound (hf : Tap f) (hg : Regular g) {M}
    (h : ∀ z, ‖z‖ ≤ ‖C‖ → ‖g z‖ ≤ M) : ‖listen f g‖ ≤ M := by
  rw [listen, norm_mul, norm_inv, norm_algebraMap', inv_mul_le_iff₀ (by tfast)]
  apply norm_whole_le (hf.whole'.mul_right hg.ni)
  refine weighted_short (hf.short.mul_right _) (norm_nonneg _) fun z hz => ?_
  rw [Pi.mul_apply, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf.bound z)).trans (h z hz)

private lemma delta (hf : Tap f) (hg : Regular g) (hj : Regular j) {M}
    (h : ∀ z, ‖z‖ ≤ ‖C‖ → ‖g z - j z‖ ≤ M) : ‖listen f g - listen f j‖ ≤ M := by
  rw [listen, listen, ← mul_sub, ← whole_sub (hf.whole'.mul_right hg.ni) (hf.whole'.mul_right hj.ni),
    show (fun x => _ - _) = f * (g - j) from (mul_sub f g j).symm]
  exact hf.listen_bound (hg.sub hj) h

private lemma factor (hf : Tap f) (hg : Regular g) (a : 𝓒) :
    a * listen f g = listen f (a • g) := by
  rw [listen, listen, mul_left_comm, ← whole_const_mul (hf.whole'.mul_right hg.ni)]
  have he : f * (a • g) = fun y => a * (f*g) y := funext fun _ => mul_left_comm ..
  rw [he]

private lemma near (hf : Tap f) (hg : Regular g) {a M}
    (h : ∀ z, ‖z‖ ≤ ‖C‖ → ‖g z - a‖ ≤ M) : ‖listen f g - a‖ ≤ M := by
  have he : listen f (fun _ => a) = a := by
    unfold listen
    change _ * whole (fun z => f z * a) = _
    rw [whole_mul_const hf.whole', hf.mass, inv_mul_cancel_left₀ ((map_ne_zero _).mpr (by tfast))]
  exact he ▸ hf.delta hg (.const _) h

end Tap

variable [Capacity] [Dispersion.Data] [Dispersion.Law]
  {i j : trios.Idx}

/-- Source profile for a spun line: `C * icft` of the wing-based pulse spectrum. -/
def beat (i : trios.Idx) : 𝓡 → 𝓒 := (C : 𝓒) • icft (Dispersion.hat i)

private lemma hat_short (hi : trios.Spin i) : Short (Dispersion.hat i) ‖rho‖ :=
  fun _ h => (Dispersion.Law.shape hi).short_hat h.not_ge

private lemma hat_band (hi : trios.Spin i) : FourierTransform.Band (Dispersion.hat i) ‖C‖ := by
  rw [show ‖C‖ = ‖rho‖⁻¹ by tfast]
  exact band_zone (Dispersion.Law.shape hi).jet_hat

private lemma hat_test (hi : trios.Spin i) : Test (Dispersion.hat i) :=
  ⟨(Dispersion.Law.shape hi).regular_hat, ⟨_, hat_short hi⟩, ⟨_, hat_band hi⟩⟩

private lemma beat_jet (hi : trios.Spin i) :
    ∃ M, ∀ z, JetBound {v | ‖v‖ ≤ ‖rho‖⁻¹} (beat i) z M :=
  (band_box
    (by tfast)).mp ((Band.const _).mul ((hat_short hi).band_icft (hat_test hi).whole.ni))

private lemma beat_fit (hi : trios.Spin i) : zTile.Fits (beat i) := by
  obtain ⟨M, h⟩ := beat_jet hi
  exact ⟨((hat_test hi).icft.smul _).reg, M, fun z _ => (h z).mono_set fun _ (hv : _ ≤ ‖K‖⁻¹) =>
    hv.trans (by tfast : ‖K‖⁻¹ ≤ ‖rho‖⁻¹)⟩

open Classical in
def note (i : trios.Idx) : TrigonometricField slab :=
  if hi : trios.Spin i then TrigonometricField.snd (TrigonometricField.of _ (beat_fit hi)) else 0

variable {t : 𝓡}

lemma note_line (hi : trios.Spin i) (ht : t ∈ timeTile.dom) : line t (note i) = beat i := by
  funext z
  have hx : (t, z) ∈ slab.dom := ⟨ht, trivial⟩
  rw [line, note, dite_eq_left hi, TrigonometricField.snd_apply _ hx,
    TrigonometricField.of_apply _ _ hx.2]

lemma note_dt (hi : trios.Spin i) : TrigonometricField.dt (note i) = 0 := by
  rw [TrigonometricField.dt, note, dite_eq_left hi]
  exact TrigonometricField.pd_snd_eq_zero _ rfl

lemma beat_star (h : trios.Adj i j) : star (beat i) = beat j := by
  have hf : Dispersion.hat j = fun ξ => star (Dispersion.hat i (-ξ)) :=
    funext fun ξ => by rw [Dispersion.Law.star_hat h, neg_neg]
  rw [beat, beat, hf, icft_conj_reflect (hat_test h.spin).whole,
    star_smul, star_ofReal]

lemma note_star (h : trios.Adj i j) : star (note i) = note j :=
  TrigonometricField.ext fun ⟨t, z⟩ hx => by
    change star (line t _) z = line t _ z
    rw [note_line h.spin hx.1, note_line h.symm.spin hx.1, beat_star h]

lemma cft_beat (hi : trios.Spin i) (ξ) : cft (beat i) ξ = C * Dispersion.hat i ξ := by
  have h := hat_test hi
  rw [beat, cft_smul h.icft.whole, h.cft_icft]; rfl

lemma tap (hi : trios.Spin i) : Tap (beat i) := by
  have h := hat_test hi
  have hs := Dispersion.Law.shape hi
  refine ⟨(beat_fit hi).1, ((hat_band hi).short_icft h (norm_nonneg _)).smul _, ?_, ?_⟩
  · intro z
    rw [beat, Pi.smul_apply, norm_smul, norm_algebraMap']
    suffices ‖icft (Dispersion.hat i) z‖ ≤ ‖rho‖ by trop [this]
    apply norm_icft_le h.whole
    exact weighted_one (hat_short hi) (norm_nonneg _) (fun q => (hs.jet_hat q).norm)
  · rw [← cft_apply_zero, cft_beat hi, hs.hat_zero, mul_one]

lemma note_short (hi : trios.Spin i) (ht : t ∈ timeTile.dom) : Short (line t (note i)) ‖C‖ :=
  (note_line hi ht).symm ▸ (tap hi).short

lemma note_pulse (hi : trios.Spin i) : Pulse .narrow (note i) := by
  obtain ⟨M, h⟩ := beat_jet hi
  refine ⟨.of_pd_eq_zero (fun _ _ => norm_nonneg _) (note_dt hi), ⟨M, ?_⟩,
    fun ht hz => note_short hi ht ((by tfast : ‖C‖ ≤ _).trans_lt hz)⟩
  rintro ⟨t, z⟩ hx
  apply (TrigonometricField.rateAt_right_iff_cjet (by tfast : 0 < ‖rho‖) hx).mpr
  change JetBound _ (line t _) _ _
  rw [note_line hi hx.1]
  exact h z

/-- Normalized inverse multiplier acting on an envelope. -/
def amplify (i : trios.Idx) (u : TrigonometricField slab) : TrigonometricField slab :=
  trios.diag i • (delta*X/C) • demod (ℓ i) (op true (ℓ i) (demod (-ℓ i) u))

/-- Bound wave for this source. -/
def hum (i : trios.Idx) := amplify i (note i)

lemma hum_pulse (hi : trios.Spin i) : Pulse .narrow (hum i) := by
  unfold hum amplify
  exact (((move true).pulse _ (by rw [demod_neg']; exact note_pulse hi)).rsmul _).smul _

lemma hum_push (hi : trios.Spin i) :
    op false (ℓ i) (demod (-ℓ i) (hum i)) =
      trios.diag i • (delta*X/C) • demod (-ℓ i) (note i) := by
  rw [hum, amplify]
  simp only [← algebraMap_smul 𝓒 (delta*X/C), map_smul, demod_neg]
  rw [show op false _ (op true _ _) = _ from reciprocal false (isK_ℓ i)
    (by rw [demod_neg']; exact note_pulse hi)]

lemma hum_short (hi : trios.Spin i) (ht : t ∈ timeTile.dom) :
    Short (line t (hum i)) ‖X‖ := by
  intro z hz
  rw [hum, amplify, line, TrigonometricField.smul_apply]
  apply smul_eq_zero_of_right
  change (delta*X/C) • demod (ℓ i) _ (t, z) = 0
  apply smul_eq_zero_of_right
  rw [demod_eq_zero]
  apply local_op _ _ ht
  intro y hy
  rw [demod_eq_zero]
  exact note_short hi ht (by trop [hy, hz])

lemma amplify_line (i u) (ht : t ∈ timeTile.dom) (z) :
    line t (amplify i u) z = (C : 𝓒)⁻¹ * cconv (ring i) (line t u) z := by
  change trios.diag i • (delta*X/C) • line t (demod _ (op true _ (demod _ u))) z =
    _ * cmul (bell i) (line t u) z
  rw [line_shift _ _ _ _ ht, demod_neg', bell, smul_cmul ((freq_test ..).shift _) (regular_line ht u),
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, Algebra.smul_def, map_div₀, gain, div_eq_mul_inv]
  ac_rfl

def echo (i : trios.Idx) (z y : 𝓡) := ring i (z - y)

lemma echo_regular (i z) : Regular (echo i z) :=
  (bell_test i).icft.reg.after ((RegularOn.const _).sub .id)

lemma amplify_note (hi : trios.Spin i) (u) (ht : t ∈ timeTile.dom) (z) :
    line t (amplify i (note i * u)) z = listen (beat i) (line t u * echo i z) := by
  rw [amplify_line _ _ ht,
    show line t (note i * u) = _ from (congrArg (· * line t u) (note_line hi ht)),
    ring, cconv_comm (bell_test i).icft.whole ((tap hi).whole'.mul_right (regular_line ht u).ni),
    listen, ← mul_assoc]
  rfl

lemma hum_line (hi : trios.Spin i) (ht : t ∈ timeTile.dom) :
    line t (hum i) = fun z => listen (beat i) (echo i z) :=
  funext fun z => by
    have h := amplify_note hi 1 ht z
    rwa [mul_one, show line t (1 : TrigonometricField slab) = 1 from rfl, one_mul] at h

lemma hum_bound (hi : trios.Spin i) : ‖hum i‖ ≤ 1 := by
  refine TrigonometricField.norm_le fun ⟨t, z⟩ hx => ?_
  change ‖line t _ z‖ ≤ _
  rw [hum_line hi hx.1]
  exact (tap hi).listen_bound (echo_regular _ _) (fun _ _ => ringing hi _)

lemma hum_lip (hi : trios.Spin i) (ht : t ∈ timeTile.dom) (z z') :
    ‖line t (hum i) z - line t (hum i) z'‖ ≤ ‖z - z'‖ / ‖X‖ := by
  rw [hum_line hi ht]
  apply (tap hi).delta (echo_regular _ _) (echo_regular _ _)
  intro y _
  rw [← sub_sub_sub_cancel_right z z' y]
  exact ring_lip hi _ _

lemma echo_near (hi : trios.Spin i) (ht : t ∈ timeTile.dom)
    {z y} (hy : ‖y‖ ≤ ‖C‖) : ‖echo i z y - line t (hum i) z‖ ≤ ‖C‖ / ‖X‖ := by
  rw [norm_sub_rev, hum_line hi ht]
  apply (tap hi).near (echo_regular _ _)
  intro x hx
  apply (ring_lip hi (z - x) (z - y)).trans
  rw [sub_sub_sub_cancel_left]
  trop [hx, hy]

lemma hum_near (hi : trios.Spin i) (ht : t ∈ timeTile.dom)
    {z} (hz : ‖z‖ ≤ ‖C‖) : ‖line t (hum i) z - 1‖ ≤ ‖C‖ / ‖X‖ := by
  rw [norm_sub_rev]
  refine um_trans ?_ (echo_near hi ht hz)
  rw [echo, sub_self, norm_sub_rev]; exact ring_zero hi

/-! ## The normalized pickup test -/

section
open TrigonometricField
omit [Capacity] [Dispersion.Data] [Dispersion.Law]

/-- Integrate the axial variable across the large finite interval. -/
abbrev table : TrigonometricField slab →L[𝓒] TrigonometricField timeTile :=
  stripe (l := -emissionTimescale) (r := emissionTimescale) fun _ _ => trivial

lemma table_apply (u) (ht : t ∈ timeTile.dom) : table u t =
    intervalIntegral (-emissionTimescale) emissionTimescale (line t u) :=
  stripe_apply _ u ht

lemma table_dt (u) : pd 1 (table u) = table (dt u) :=
  pd_stripe _ 1 u

end

/-- Conjugate tap averaging the wave; divide by this for exact normalization. -/
def strength (i : trios.Idx) :=
  listen (star (beat i)) (fun z => listen (beat i) (echo i z))

/-- Normalized test for extracting bound-wave amplitude. -/
def pickup (i : trios.Idx) :=
  (strength i)⁻¹ • (C : 𝓒)⁻¹ • table.comp (ContinuousLinearMap.mul 𝓒 _ (star (note i)))

lemma pickup_eq (i u) : pickup i u =
    (strength i)⁻¹ • (C : 𝓒)⁻¹ • table (star (note i) * u) := rfl

lemma pickup_pd (hi : trios.Spin i) (u) : TrigonometricField.pd 1
    (pickup i u) = pickup i (TrigonometricField.dt u) := by
  rw [pickup_eq, pickup_eq, map_smul, map_smul, table_dt, TrigonometricField.dt,
    TrigonometricField.pd_mul, TrigonometricField.pd_star,
    ← TrigonometricField.dt, note_dt hi, star_zero, zero_mul, zero_add]

lemma pickup_apply (hi : trios.Spin i) (u) (ht : t ∈ timeTile.dom) :
    pickup i u t = (strength i)⁻¹ * listen (star (beat i)) (line t u) := by
  have h := (tap hi).conjugate
  rw [pickup_eq, TrigonometricField.smul_apply, TrigonometricField.smul_apply, table_apply _ ht,
    show line t (star (note i) * u) = star (beat i) * line t u by rw [← note_line hi ht]; rfl,
    ← (h.whole'.mul_right (regular_line ht u).ni).eq_intervalIntegral
      (h.short.mul_right _) (cpowN_pos _) (by tfast)]
  rfl

lemma strength_eq (hi : trios.Spin i) (ht : t ∈ timeTile.dom) :
    strength i = listen (star (beat i)) (line t (hum i)) := by rw [strength, hum_line hi ht]

lemma strength_near (hi : trios.Spin i) :
    ‖strength i - 1‖ ≤ ‖C‖ / ‖X‖ := by
  obtain ⟨t, ht⟩ := timeTile.nonempty
  have h := (tap hi).conjugate
  rw [strength_eq hi ht]
  exact h.near (regular_line ht _) (fun _ => hum_near hi ht)

lemma norm_strength (hi : trios.Spin i) : ‖strength i‖ = 1 := by trop [strength_near hi]

lemma strength_ne (hi : trios.Spin i) : strength i ≠ 0 :=
  norm_ne_zero_iff.mp ((norm_strength hi).trans_ne one_ne_zero)

lemma pickup_hum (hi : trios.Spin i) : pickup i (hum i) = 1 :=
  TrigonometricField.ext fun _ ht => by
    rw [pickup_apply hi _ ht, ← strength_eq hi ht, inv_mul_cancel₀ (strength_ne hi)]
    rfl

variable {u : TrigonometricField slab} {M : ℝ}

lemma pickup_bound (hi : trios.Spin i) (ht : t ∈ timeTile.dom)
    (hu : ∀ z, ‖u (t, z)‖ ≤ M) : ‖pickup i u t‖ ≤ M := by
  rw [pickup_apply hi u ht, norm_mul, norm_inv, norm_strength hi, inv_one, one_mul]
  exact (tap hi).conjugate.listen_bound (regular_line ht _) (fun z _ => hu z)

lemma pickup_time (hi : trios.Spin i) (a u) :
    pickup i (TrigonometricField.fst a * u) = a * pickup i u :=
  TrigonometricField.ext fun t ht => by
    have he : line t (TrigonometricField.fst a * u) = a t • line t u := by
      funext z
      rw [line, TrigonometricField.mul_apply, TrigonometricField.fst_apply _
        (show (t, z) ∈ slab.dom from ⟨ht, trivial⟩)]
      rfl
    rw [pickup_apply hi _ ht, TrigonometricField.mul_apply, pickup_apply hi _ ht, he,
      ← (tap hi).conjugate.factor (regular_line ht u), mul_left_comm]

lemma pickup_shift (hi : trios.Spin i) {l} (hl : l ≠ ℓ i) (hu : Pulse .narrow (demod l u)) :
    pickup i (demod (ℓ i) u) = 0 := by
  let v := demod (ℓ i) u
  have hv : Pulse .narrow (demod (l - ℓ i) (star (note i) * v)) := by
    rw [demod_mul_right, show v = demod (ℓ i) u from rfl, ← demod_add, sub_add_cancel]
    exact (note_pulse hi).star.mul hu
  refine TrigonometricField.ext fun t ht => ?_
  have hz : Width.narrow.zMax < ‖0 - k (l - ℓ i)‖ := by
    rw [zero_sub, norm_neg]
    exact (show ‖rho‖ < 1 by tfast).trans_le (one_le_norm_k (sub_ne_zero.mpr hl))
  have hw : cft (star (beat i) * line t v) 0 = 0 := by
    rw [← note_line hi ht]
    exact (hv.kTest_of_demod ht).spec hz
  rw [pickup_apply hi v ht, listen, ← cft_apply_zero, hw,
    mul_zero, mul_zero, TrigonometricField.zero_apply]

/-- Rank-one approximation. Both terms are taps on the short pulse; moving the source
point across this pulse, the kernel evaluated at the output stays close to the
bound wave, even after the pickup normalization. -/
lemma rank (h : trios.Adj i j) (ht : t ∈ timeTile.dom)
    (hu : ∀ z, ‖u (t, z)‖ ≤ M) (z) :
    ‖amplify i (note i * u) (t, z) - pickup j u t * hum i (t, z)‖ ≤ (‖C‖/‖X‖) * M := by
  have hi := h.spin
  have hj := h.symm.spin
  let a := line t (hum i) z
  change ‖line t _ z - _ * a‖ ≤ _
  rw [amplify_note hi _ ht, pickup_apply hj u ht, beat_star h.symm, mul_comm _ a, ← mul_assoc,
    (tap hi).factor (regular_line ht u)]
  refine (tap hi).delta ((regular_line ht u).mul (echo_regular i z))
    (j := (a * (strength j)⁻¹) • line t u)
    ((RegularOn.const _).mul (regular_line ht u)) ?_
  intro y hy
  have ha : ‖a‖ ≤ 1 := ((hum i).norm_apply_le _).trans (hum_bound hi)
  have he : ‖echo i z y - a‖ ≤ _ := echo_near hi ht hy
  change ‖line t u y * _ - a * (strength j)⁻¹ * line t u y‖ ≤ _
  rw [mul_comm (line t u y), ← sub_mul, norm_mul]
  refine mul_le_mul (um_trans he ?_) (hu y) (norm_nonneg _) (by positivity)
  rw [← div_eq_mul_inv, sub_div' (strength_ne hj), ← mul_sub_one]
  trop [ha, norm_strength hj, strength_near hj]

/-! ## Packaging -/

abbrev data : Data where
  back := op true
  push := op false
  undo := lift
  θ := note
  g := hum
  ν := pickup

attribute [local instance] data

lemma scaled (i u) :
    (delta*X/C) • bindOp i u = (trios.diag i)⁻¹ • amplify i u := by
  unfold amplify
  rw [inv_smul_smul₀]
  · rfl
  · exact norm_ne_zero_iff.mp ((trios.norm_diag i).trans_ne one_ne_zero)

lemma waves (hi : trios.Spin i) : Wave i where
  pulse_θ := note_pulse hi
  pulse_g := hum_pulse hi
  bound_θ := TrigonometricField.norm_le fun ⟨t, z⟩ hx => by
    change ‖line t (note i) z‖ ≤ _
    rw [note_line hi hx.1]
    exact (tap hi).bound z
  bound_g := hum_bound hi
  g_near ht hz := hum_near hi ht hz
  g_lip ht z z' := hum_lip hi ht z z'
  θ_short ht hz := note_short hi ht hz
  g_short ht hz := hum_short hi ht hz
  push_g := hum_push hi
  bound_ν ht hu := pickup_bound hi ht hu
  ν_g := pickup_hum hi
  dt_ν := pickup_pd hi
  ν_time_mul := pickup_time hi
  ν_shift _ hl hu := pickup_shift hi hl hu

lemma law : Law where
  undo_apply := lift_apply
  moves_back := move true
  moves_push := move false
  bounds ht hu z := {
    back := fun l => (cost_inverse l).bound ht hu z
    push := fun l => (cost_forward l).bound ht hu z
    regular := fun h => (cost_regular h).bound ht hu z
    unselected := fun h => (cost_unselected h).bound ht hu z
    cheap := cheap ht hu z
    saturated := fun l => fun _ => saturated ht hu z l _
  }
  back_push hk := fun hu => reciprocal true hk hu
  push_back hk := fun hu => reciprocal false hk hu
  macro_undo := lift_macro
  good_undo := lift_good
  kp_undo := lift_k
  wave := waves
  star_θ := note_star
  rank {i j} h {u t _} ht hu z := by
    have hx : (t, z) ∈ slab.dom := ⟨ht, trivial⟩
    rw [scaled, ← smul_sub, TrigonometricField.smul_apply,
      norm_smul, norm_inv, trios.norm_diag, inv_one, one_mul,
      TrigonometricField.sub_apply, TrigonometricField.mul_apply, TrigonometricField.fst_apply _ hx]
    exact rank h ht hu z

lemma spectrum : Frequency where
  cft_push hl := fun hu => fun ht => cft_op false hl hu ht
  cft_θ {i} hi {t} ht q := by
    change cft (line t (note i)) q = _
    rw [note_line hi ht, cft_beat hi]

end HarmonicTransfer.Binding.Construction

namespace HarmonicTransfer.Binding

open Analysis.AsymptoticField

public theorem build :
    WStep (Dispersion.Law) (Data Law : Frequency) := by
  refine Filter.Eventually.of_forall ?_
  intro _ _ _ _ _
  exact ⟨Construction.data, Construction.law, Construction.spectrum⟩

end HarmonicTransfer.Binding

end

end OAI.MathematicalPhysics.NavierStokes
