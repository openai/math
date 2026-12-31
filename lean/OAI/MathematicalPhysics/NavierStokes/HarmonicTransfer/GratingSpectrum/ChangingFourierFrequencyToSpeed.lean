module

public import OAI.Analysis.AsymptoticField.FourierTransform.Inversion
import OAI.Analysis.AsymptoticField.Offset
import OAI.Analysis.AsymptoticField.Integral
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Changing Fourier frequency to speed

Here is the basic single-label grating formula (Paper II A7.6, A9.3).
Changing variables in the Fourier inversion integral produces a density
over the continuum of speeds. Its reconstruction property is
`Window.restore`; the time-dependent version satisfies explicit jet
bounds `cjet_profile`.

`f` already carries spatial modulation, typically with wavenumber very near
`ω` or `ω/2`, and spectral width much smaller than `‖ω‖`.
-/

open OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.GratingSpectrum

open Analysis.AsymptoticField Set

variable [Scale]

/-- The speed profile synthesizing a spatial datum at temporal frequency `ω`. -/
def profile (ω : 𝓡) (f : 𝓡 → 𝓒) (q : 𝓡) : 𝓒 :=
  (|ω| / q ^ 2) • icft f (-(ω / q))

variable {f g : 𝓡 → 𝓒} {ω k q : 𝓡} {H W M : ℝ}

theorem profile_zero : profile ω 0 = 0 := by
  funext q
  simp [profile, icft_zero]

theorem profile_add (hf : Whole f) (hg : Whole g) :
    profile ω (f + g) = profile ω f + profile ω g := by
  funext q
  simp only [profile, icft_add hf hg, Pi.add_apply, smul_add]

theorem profile_smul (hf : Whole f) (c : 𝓒) :
    profile ω (c • f) = c • profile ω f := by
  funext q
  rw [Pi.smul_apply, profile, profile, icft_smul hf, Pi.smul_apply]
  exact smul_comm ..

theorem profile_star (hf : Whole f) :
    profile (-ω) (star f) = star (profile ω f) := by
  funext q
  simp only [profile, Pi.star_apply, abs_neg, icft, neg_div, neg_neg,
    cft_star hf, star_smul, star_trivial, star_div₀, star_ofReal]

theorem norm_profile_le (hf : Whole f) (hs : Short f W) (hW : 0 ≤ W)
    (hb : ∀ z, ‖f z‖ ≤ M) (hq : ‖q‖ = 1) :
    ‖profile ω f q‖ ≤ ‖ω‖ * W * M := by
  rw [profile, norm_smul, norm_div, norm_abs_eq_norm, norm_pow, hq, one_pow, div_one, mul_assoc]
  refine mul_le_mul_of_nonneg_left (norm_icft_le hf ?_ _) (norm_nonneg _)
  simpa only [max_eq_left hW] using hs.weighted_bound hb

/-- Frequency window of the spatial datum, centered at `k`. -/
structure Window (f : 𝓡 → 𝓒) (k : 𝓡) (H : ℝ) : Prop where
  reg : Regular f
  exists_short : ∃ W, Short f W
  band : Band (fun z => wave (-k * z) * f z) H
  nonneg : 0 ≤ H

theorem Window.test' (hf : Window f k H) :
    Test (fun z => wave (-k * z) * f z) where
  reg := ((RegularOn.const _).mul RegularOn.id).wave.mul hf.reg
  exists_short := hf.exists_short.imp (fun _ hs => hs.mul_left _)
  exists_band := ⟨_, hf.band⟩

theorem Window.test (hf : Window f k H) : Test f := by
  simpa only [← mul_assoc, ← wave_add, neg_mul, add_neg_cancel, wave_zero, one_mul]
    using hf.test'.modulate k

theorem Window.freq (hf : Window f k H) {ξ : 𝓡} (hx : icft f ξ ≠ 0) :
    ‖k + ξ‖ ≤ H := by
  by_contra! h
  have h0 := hf.band.short_icft hf.test' hf.nonneg h
  rw [icft, cft_modulate, neg_add_rev, add_sub_cancel_right] at h0
  exact hx h0

theorem Window.detune (hf : Window f k H) (h : profile ω f q ≠ 0) :
    ‖k - ω / q‖ ≤ H := by
  rw [sub_eq_add_neg]
  apply hf.freq
  intro h0
  exact h (by rw [profile, h0, smul_zero])

/-! ## Frequency-to-speed change in the inversion formula -/

section Inversion

/- First change to the variable c-1/q, c the reciprocal reference
speed. Endpoints have opposite signs, of norm one. Then use a full-line
affine change (automatically handles either sign of ω). -/

variable {c : 𝓡}

private theorem whole_step (hf : Whole f) (hs : Short f W) (hW : W < 1)
    (hc : c ∈ Icc (1 / 2) 1) :
    intervalIntegral (1 / 2) 4 (fun q => (q ^ 2)⁻¹ • f (c - q⁻¹)) = whole f := by
  have hne : ∀ q ∈ uIcc (1 / 2 : 𝓡) 4, q ≠ 0 := fun _ h =>
    ((lt_min (half_pos one_pos) (by positivity)).trans_le h.1).ne'
  refine (intervalIntegral_substitution ordConnected_univ hf.ni
    ((RegularOn.const c).sub (RegularOn.id.inv hne)).ni (mapsTo_univ ..) ?deriv).trans ?_
  case deriv =>
    intro q hq
    have h := (hasDerivAt_inv (hne q hq)).const_sub c
    rw [neg_neg] at h
    exact h.hasDerivWithinAt
  have hl : 1 ≤ -(c - (1 / 2)⁻¹) := by
    rw [neg_sub]
    exact le_trans (by norm_num) (sub_le_sub_left hc.2 _)
  have hr : (4 : 𝓡)⁻¹ ≤ c - 4⁻¹ := le_trans (by norm_num) (sub_le_sub_right hc.1 _)
  have hp : 0 < (4 : 𝓡)⁻¹ := by positivity
  symm
  apply hf.eq_intervalIntegral_of_short hs (neg_pos.mp (one_pos.trans_le hl)) (hp.trans_le hr)
  · apply hW.trans_le
    simpa only [norm_neg, norm_one] using norm_mono zero_le_one hl
  · apply hW.trans_le
    simpa using norm_mono hp.le hr

private theorem whole_speed (hf : Whole f)
    (hs : ∀ ξ, f ξ ≠ 0 → ‖ξ + ω * c‖ ≤ W)
    (hW : W < ‖ω‖) (hc : c ∈ Icc (1 / 2) 1) (hω : 0 < ‖ω‖) :
    intervalIntegral (1 / 2) 4 (fun q => (|ω| / q ^ 2) • f (-(ω / q))) = whole f := by
  have hn := norm_pos_iff.mp hω
  let g u := |ω| • f (ω * u + -(ω * c))
  have hw := hf.comp_affine hn (-(ω * c))
  have hw' : Whole g := hw.smul _
  have hs' : Short g (W / ‖ω‖) := by
    intro u hu
    have : f (ω * u + -(ω * c)) = 0 := by
      by_contra h
      have hle := hs _ h
      rw [neg_add_cancel_right, norm_mul] at hle
      exact hu.not_ge ((le_div_iff₀' hω).mpr hle)
    exact (congrArg (|ω| • ·) this).trans (smul_zero _)
  calc
    _ = intervalIntegral (1 / 2) 4 (fun q => (q ^ 2)⁻¹ • g (c - q⁻¹)) := by
      apply intervalIntegral_congr
      intro q _
      dsimp only [g]
      rw [smul_smul, mul_comm _ |ω|, mul_sub, sub_add_eq_add_sub, add_neg_cancel, zero_sub]
      simp only [div_eq_mul_inv]
    _ = whole g := whole_step hw' hs' ((div_lt_one hω).mpr hW) hc
    _ = whole f := by
      dsimp only [g]
      rw [whole_smul hw, whole_comp_affine hf hn, smul_smul, mul_inv_cancel₀ (abs_ne_zero.mpr hn),
        one_smul]

/-- Speed integration synthesizes the desired thickness. -/
theorem Window.restore (hf : Window f k H)
    (hH : H < ‖ω‖) (hc : c ∈ Icc (1 / 2) 1) (hk : ‖k - ω * c‖ < ‖ω‖) (z : 𝓡) :
    intervalIntegral (1 / 2) 4 (fun q => wave (ω / q * z) * profile ω f q) = f z := by
  let g ξ := wave (-z * ξ) * icft f ξ
  have hw : Whole g := hf.test.icft.whole.modulate _
  have hs ξ (h : g ξ ≠ 0) : ‖ξ + ω * c‖ ≤ max H ‖k - ω * c‖ := by
    have hv : icft f ξ ≠ 0 := fun h0 => h (by dsimp [g]; rw [h0, mul_zero])
    rw [show ξ + ω * c = (k + ξ) - (k - ω * c) by abel]
    exact um_sub' (hf.freq hv) le_rfl
  calc
    _ = intervalIntegral (1 / 2) 4 (fun q => (|ω| / q ^ 2) • g (-(ω / q))) := by
      apply intervalIntegral_congr
      intro q _
      dsimp only [g, profile]
      rw [neg_mul_neg, mul_comm z, mul_smul_comm]
    _ = whole g := whole_speed hw hs (max_lt hH hk) hc (hf.nonneg.trans_lt hH)
    _ = f z := congrFun hf.test.cft_icft z

end Inversion

/-! ## Adding time; jets in speed and time -/

section Jets

variable {F : 𝓡 × 𝓡 → 𝓒}

private def kernel (ω : 𝓡) (F : 𝓡 × 𝓡 → 𝓒) (p : 𝓡 × 𝓡) (z : 𝓡) :=
  wave (-(ω / p.2) * z) * F (p.1, z)

private theorem profile_eq :
    (fun p : 𝓡 × 𝓡 => profile ω (fun z => F (p.1, z)) p.2) =
    fun p => (|ω| / p.2 ^ 2) • (whole (kernel ω F p) *
      ((2 * cpi : 𝓡) : 𝓒)⁻¹) := by
  funext p
  rw [profile, icft, cft, neg_neg, ← div_eq_mul_inv]
  rfl

private theorem regular_kernel (hf : Regular F) :
    RegularOn (Function.uncurry (kernel ω F)) ({p | p.2 ≠ 0} ×ˢ univ) :=
  (((RegularOn.const _).div RegularOn.id.fst.snd (fun _ h => h.1)).neg.mul RegularOn.id.snd).wave.mul
    (hf.after (RegularOn.id.fst.fst.prod RegularOn.id.snd))

private theorem short_kernel (hs : ∀ a, Short (fun z => F (a, z)) W) :
    ∀ p ∈ {p : 𝓡 × 𝓡 | p.2 ≠ 0}, Short (kernel ω F p) W :=
  fun _ _ => (hs _).mul_left _

private theorem speed_open : IsOpen {p : 𝓡 × 𝓡 | p.2 ≠ 0} :=
  isOpen_ne_fun continuous_snd continuous_const

theorem regular_profile (hf : Regular F) (hs : ∀ a, Short (fun z => F (a, z)) W) :
    RegularOn (fun p : 𝓡 × 𝓡 => profile ω (fun z => F (p.1, z)) p.2)
      {p | p.2 ≠ 0} := by
  rw [profile_eq]
  apply RegularOn.smul
  · apply (RegularOn.const _).div (RegularOn.id.snd.pow _)
    exact fun _ h => pow_ne_zero _ h
  · exact (RegOn.whole (regular_kernel hf) speed_open (short_kernel hs)).mul (RegularOn.const _)

/-- Profile has the same time rate and speed rate at most the product of the
frequency and the spatial width (or one, if larger). -/
theorem cjet_profile (hf : Regular F) (hs : ∀ a, Short (fun z => F (a, z)) W)
    {p : 𝓡 × 𝓡} (hq : ‖p.2‖ = 1) {A B : ℝ}
    (hW : 0 ≤ W) (hA : 0 ≤ A) (hB : 0 ≤ B) (hB' : B ≤ 1) (hc : ‖ω‖ * W * B ≤ 1)
    (hj : ∀ z, JetBound {v | ‖v‖ ≤ A} (fun a => F (a, z)) p.1 M) :
    JetBound ({v | ‖v‖ ≤ A} ×ˢ {v | ‖v‖ ≤ B})
      (fun r : 𝓡 × 𝓡 => profile ω (fun z => F (r.1, z)) r.2) p (‖ω‖ * W * M) := by
  let P := {v : 𝓡 | ‖v‖ ≤ A} ×ˢ {v : 𝓡 | ‖v‖ ≤ B}
  have hid : PositiveOrderJetBound P (fun r => r) p P :=
    PositiveOrderJetBound.id (by simp [P, hA, hB]) le_rfl
  have dq := hid.snd.toOffset hB
  have hn := norm_pos_iff.mp (hq.symm ▸ zero_lt_one : 0 < ‖p.2‖)
  have jac := (JetBound.const |ω|).div (((dq.mono hB').cjet hq.le).pow 2) (pow_ne_zero _ hn)
    (by rw [norm_pow, hq])
  have dphase := (dq.const_div ω hn (hB'.trans_eq hq.symm)).neg
  rw [hq, inv_one, one_mul, mul_one] at dphase
  have hw : JetBound P (fun r => whole (kernel ω F r)) p (W * M) := by
    apply cjet_whole (regular_kernel hf) speed_open (short_kernel hs) hn
    intro z
    rcases le_or_gt ‖z‖ W with hz | hz
    · refine ⟨M, ?_, mul_le_mul_of_nonneg_right hz (hj z).nonneg⟩
      have hd := (dphase.mul_const z).mono
        (mul_le_mul_of_nonneg_left hz dphase.nonneg)
      exact ((hd.wave (by rwa [mul_right_comm])).mul ((hj z).comp hid.fst)).mono (one_mul _).le
    · refine ⟨0, ?_, by rw [mul_zero]; exact mul_nonneg hW (hj z).nonneg⟩
      refine (JetBound.zero le_rfl).congr (Filter.Eventually.of_forall fun r => ?_)
      dsimp only
      rw [kernel, show F (r.1, z) = 0 from hs _ hz, mul_zero]
  rw [profile_eq]
  apply (jac.smul (hw.mul (JetBound.const _))).mono
  rw [norm_abs_eq_norm, one_pow, div_one, norm_inv, norm_coe_two_mul_cpi, inv_one, mul_one, mul_assoc]

end Jets
end HarmonicTransfer.GratingSpectrum

end

end OAI.MathematicalPhysics.NavierStokes
