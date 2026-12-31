module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Chamber.Viscous
public import OAI.Analysis.IncompressibleFlow.Vorticity.Equations
public import OAI.Analysis.IncompressibleFlow.Vorticity.ParabolicDuhamel
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-! # Smoothing for the chamber and its passive equations

Particularly, we control a passive evolution's first derivative using just
sup-norm bounds on both vorticities (active and passive), without an
exponential loss or a loss of derivatives on the initial data. And we have
cruder high-norm control, but still polynomial.

This file proves the `SmoothCore` group.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

open Filter Set _root_.MeasureTheory
open scoped Topology Real ContDiff NormEstimates.FastNormed FastVector

namespace Vorticity.Chamber

open scoped FastVorticity
open RCLike (re)

/-! ## General one-derivative gain

Here is the general-purpose estimate for use both on the first gradient
(sharp polynomial dependence) and in bootstrapping regularity (any polynomial).

Writing `X` for the high norm and `A` for a bound on the norm one level below,
we allow a forcing of size D X + K D² A/r, where r is 1 or a square-root
initial time weight, and K controls the inverse viscosity.
Then X is bounded by CKDA/r. The proof restarts Duhamel on a time
interval at most a small constant times 1/(KD²), and absorbs.

We also record a sharper low-norm estimate for short times, if the
viscosity is nearly positive real.
-/

section
variable {a b s t : ℝ}

/-- Pay either the smoothing singularity or no singularity (when "full"
control is available at the initial time). -/
def timeWeight (full : Bool) (a t : ℝ) : ℝ :=
  if full then 1 else √(min 1 (t-a))

variable {full : Bool}

theorem timeWeight_le : timeWeight full a t ≤ 1 := by
  unfold timeWeight
  split
  · exact le_rfl
  · exact (Real.sqrt_le_sqrt (min_le_left ..)).trans Real.sqrt_one.le

theorem timeWeight_pos (ht : a < t) : 0 < timeWeight full a t := by
  have h : 0 < t - a := sub_pos.mpr ht
  unfold timeWeight
  split <;> positivity

theorem continuous_timeWeight : Continuous (timeWeight full a) := by
  cases full
  · exact (continuous_const.min (continuous_id.sub continuous_const)).sqrt
  · exact continuous_const

/-- Choose a restart window, adapting to the time weight so the weight
is comparable throughout, and the window is short enough for absorption.
We can pay for the heat-flow term:
either the heat acts for long enough or we have initial control. -/
private theorem window (full : Bool) (ht : a < t) {q : ℝ} (hq : 2 ≤ q) :
    ∃ s ∈ Ico a t, t - s ≤ 1 ∧ √(t-s) ≤ 1/q ∧
      (timeWeight full a t ≤ q * √(t-s) ∨ s = a ∧ full = true) ∧
      ∀ r ∈ Ioo s t, timeWeight full a t ≤ 2 * timeWeight full a r := by
  have hp := timeWeight_pos (full := full) ht
  have hw := timeWeight_le (full := full) (a := a) (t := t)
  let d := (timeWeight full a t / q)^2
  have hd : 0 < d := by unfold d; pay [hp, hq]
  have hsmall : full = false → d ≤ (t-a)/2 := by
    rintro rfl
    unfold d timeWeight
    simp only [Bool.false_eq_true, ↓reduceIte]
    pay [sub_pos.mpr ht, hq]
  let s := max a (t-d)
  have hs : s ∈ Ico a t := ⟨le_max_left .., max_lt ht (sub_lt_self _ hd)⟩
  have hlen : t-s ≤ d := sub_le_comm.mp (le_max_right ..)
  unfold d at hlen
  refine ⟨s, hs, ?_, ?_, ?_, ?_⟩
  · pay [hp, hw, hq, hlen]
  · pay [hp, hw, hq, hlen, sub_pos.mpr hs.2]
  · by_cases he : a ≤ t-d
    · have heq : t-s = d := by simp [s, max_eq_right he]
      left
      rw [heq]
      unfold d
      pay [hp, hq]
    · refine .inr ⟨max_eq_left (le_of_not_ge he), ?_⟩
      by_contra! hn
      have := hsmall (by simpa using hn)
      linarith
  · intro r hr
    cases full
    · have h : (t - a)/2 ≤ r - a := by linarith [hr.1, hsmall rfl]
      simp only [timeWeight, Bool.false_eq_true, ↓reduceIte]
      pay [sub_pos.mpr ht, h]
    · norm_num [timeWeight]

open Volterra

private theorem cost_neg_half (C t : ℝ) :
    cost C (-(1/2)) t = C * (2 * √t) := by
  unfold cost
  rw [show (-(1/2) + 1 : ℝ) = 1/2 by norm_num, Real.sqrt_eq_rpow]
  ring

variable {C K D A : ℝ}

private theorem integral_start {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} (hab : a ≤ b) (hf : ∀ t ∈ Ioo a b, ‖f t‖ ≤ C / √(t-a)) :
    ‖∫ t in a..b, f t‖ ≤ C * (2 * √(b-a)) := by
  have hrev : ∫ t in a..b, f (a+b-t) = ∫ t in a..b, f t := by
    rw [intervalIntegral.integral_comp_sub_left, add_sub_cancel_right, add_sub_cancel_left]
  rw [← hrev, ← cost_neg_half, ← mul_one (cost ..)]
  apply norm_integral_le_cost (by norm_num) hab
  intro t ht
  have ht' : a+b-t ∈ Ioo a b := by constructor <;> linarith [ht.1, ht.2]
  rw [mul_one, rpow_neg_half (sub_nonneg.mpr ht.2.le), ← div_eq_mul_inv]
  simpa only [show a+b-t-a = b-t by ring] using hf _ ht'

/-! ## Absorption -/

private theorem absorb (hC : 1 ≤ C) (hK : 1 ≤ K) (hD : 1 ≤ D) (hA : 0 ≤ A)
    {X : ℝ → ℝ} (hc : ContinuousOn X (Icc a b)) (hx : ∀ t, 0 ≤ X t)
    (hi : full = true → X a ≤ A)
    (hr : ∀ s t, a ≤ s → s < t → t ≤ b → t - s ≤ 1 →
      ∀ B, (∀ r ∈ Ioo s t, D * X r + K * D^2 * A / timeWeight full a r ≤ B) →
      X t ≤ min (C * √K / √(t-s) * A) (C * X s) + (C * √K) * (2 * √(t-s)) * B) :
    ∀ t ∈ Icc a b, timeWeight full a t * X t ≤ (128 * C^2) * K * D * A := by
  intro t₀ ht₀
  obtain ⟨t, ht, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, ht₀⟩
    ((continuous_timeWeight (full := full) (a := a)).continuousOn.mul hc)
  change ∀ ⦃s⦄, s ∈ Icc a b →
    timeWeight full a s * X s ≤ timeWeight full a t * X t at hm
  refine (hm ht₀).trans ?_
  rcases ht.1.eq_or_lt with rfl | ht'
  · cases full
    · simp only [timeWeight, Bool.false_eq_true, ↓reduceIte, sub_self, min_eq_right zero_le_one,
        Real.sqrt_zero, zero_mul]
      positivity
    · simp only [timeWeight, ↓reduceIte, one_mul]
      pay [hi rfl, hA, hK, hC, hD]
  by_contra! hbig
  have hp := timeWeight_pos (full := full) ht'
  obtain ⟨s, hs, hlen, hshort, hw, hcmp⟩ :=
    window full ht' (q := 32 * C * √K * D) (by pay [hC, hK, hD])
  -- If the desired bound fails at the maximum, forcing is bounded by
  -- `4 * D * X t` throughout the short interval (weight varies at most
  -- by a factor of 2). Thus the response costs at most `X t / 4`.
  have he := hr s t hs.1 hs.2 ht.2 hlen (4 * D * X t) (by
    intro r hr'
    have hr₀ : a < r := hs.1.trans_lt hr'.1
    pay [hC, hK, hD, hA, hp, hx t, hx r, hbig, hcmp r hr', timeWeight_pos (full := full) hr₀,
      hm (show r ∈ Icc a b from ⟨hr₀.le, hr'.2.le.trans ht.2⟩)])
  -- Either the elapsed time is sufficient to use A with heat smoothing,
  -- or we're starting from initial data with high norm already ≤ A.
  rcases hw with hw | ⟨rfl, hf⟩
  · pay [hC, hK, hD, hA, hp, hx t, hx s, sub_pos.mpr hs.2, hbig, hshort, hw, he]
  · pay [hC, hK, hD, hA, hp, hx t, hi hf, hx s, sub_pos.mpr hs.2, hbig, hshort, he,
      timeWeight_le (full := full) (a := s) (t := t)]

/-! ## Estimates in BUC -/

variable {𝕜 : Type} [RCLike 𝕜] {ν : ℝ → 𝕜} {i : ℕ}
variable {d : ℕ} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]

section

variable {u : ℝ → BUC (i+1) (V d) E} {S : ℝ → BUC i (V d) E}

/-- One-derivative gain given a source bound on a short interval. The
initial contribution bills the better of smoothing and persistence. -/
private theorem short (hc : PropBounds 𝕜 d E i C) (h : Diffusive ν (Icc a b)) (hab : a < b)
    (hd : b-a ≤ 1) (hl : Lower ν (Icc a b) K)
    (he : Duhamel ν (fun t => ⇑(S t)) (fun t => ⇑(u t)) (Icc a b))
    (hm : HistOn S (Icc a b))
    (hi : bcNorm i ⇑(u a) ≤ A)
    {B : ℝ} (hs : ∀ t ∈ Ioo a b, ‖S t‖ ≤ B) :
    ‖u b‖ ≤ min (C * √K / √(b-a) * A) (C * ‖u a‖) + C * √K * (2 * √(b-a)) * B := by
  have hk := hc.kernelOn h hab.le (.inr rfl) hl le_rfl hd
  rw [Real.sqrt_one, mul_one] at hk
  rw [he.buc h hab.le (.inr rfl) hm]
  refine (norm_add_le ..).trans (add_le_add (le_min ?_ ?_) ?_)
  · let f := (u a).order (Nat.le_succ _)
    have heq : prop ν (i+1) (i+1) b a (u a) = prop ν i (i+1) b a f := by
      apply DFunLike.coe_injective
      rw [h.coe_prop_lt hab, h.coe_prop_lt hab]
      rfl
    rw [heq, div_eq_mul_inv, ← rpow_neg_half (sub_nonneg.mpr hab.le)]
    exact hk.le le_rfl hab le_rfl (y := f) hi
  · exact ContinuousLinearMap.le_of_opNorm_le _ (hc.flat h hab.le _) _
  · rw [← cost_neg_half]
    apply norm_integral_le_cost hk.order hab.le
    intro t ht
    exact hk.le ht.1.le ht.2 le_rfl (hs t ht)

private theorem short_low (hc : PropBounds 𝕜 d E i C)
    {η ε : ℝ} (h : Near ν (Icc a b) η ε) (hab : a ≤ b)
    (he : Duhamel ν (fun t => ⇑(S t)) (fun t => ⇑(u t)) (Icc a b))
    (hm : HistOn S (Icc a b))
    {B : ℝ} (hs : ∀ t ∈ Ioo a b, ‖S t‖ ≤ B / √(t-a)) :
    bcNorm i ⇑(u b) ≤ (1 + C * ε) * bcNorm i ⇑(u a) + C * B * (2 * √(b-a)) := by
  let v t := (u t).order (Nat.le_succ _)
  change ‖v b‖ ≤ (1 + C * ε) * ‖v a‖ + _
  rw [Duhamel.buc (u := v) he h.visc.diffusive hab (.inl rfl) hm]
  refine (norm_add_le ..).trans (add_le_add
    (ContinuousLinearMap.le_of_opNorm_le _ (hc.near h hab _) _) ?_)
  refine integral_start hab (fun t ht => ?_)
  rw [mul_div_assoc]
  exact (ContinuousLinearMap.le_of_opNorm_le _
    (hc.flat (h.visc.diffusive.restrict ht.1.le le_rfl) ht.2.le _) _).trans
      (mul_le_mul_of_nonneg_left (hs t ht) (zero_le_one.trans hc.one_le))

end

/-! ## Conclusion on raw fields -/

variable (𝕜 d E) in
/-- Property of the constant C for gaining the derivative from i to i+1. -/
structure GainEstimate (i : ℕ) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  estimate {ν : ℝ → 𝕜} {a b L K D A : ℝ} {u S : ℝ → V d → E}
      (full : Bool)
      (hL : 0 < L) (hab : a ≤ b) (h : Diffusive ν (Icc a b)) (hl : Lower ν (Icc a b) K)
      (hD : 1 ≤ D) (hA : 0 ≤ A)
      (hu : CxPer (i+1 : ℕ) L u (Icc a b))
      (he : Duhamel ν S u (Icc a b))
      (hS : ∃ F : ℝ → BUC i (V d) E, HistOn F (Icc a b) ∧ ∀ t ∈ Icc a b, ⇑(F t) = S t)
      (hb : ∀ t ∈ Icc a b, bcNorm i (u t) ≤ A)
      (hi : full = true → bcNorm (i+1) (u a) ≤ A)
      (hr : ∀ t ∈ Ioo a b,
        bcNorm i (S t) ≤ D * bcNorm (i+1) (u t) + K * D^2 * A / timeWeight full a t) :
    (∀ t ∈ Icc a b, 0 < timeWeight full a t →
      bcNorm (i+1) (u t) ≤ C * K * D * A / timeWeight full a t) ∧
    (∀ {η ε}, Near ν (Icc a b) η ε → ∀ t ∈ Icc a b,
      bcNorm i (u t) ≤ (1 + C * ε) * bcNorm i (u a) + C * K * D^2 * A * √(t-a))

variable (𝕜 d E) in
/-- Gain a derivative by the restart / absorption procedure. -/
theorem exists_gainEstimate (i : ℕ) : ∃ C, GainEstimate 𝕜 d E i C := by
  obtain ⟨C, hc⟩ := exists_propBounds 𝕜 d E i
  have hC := hc.one_le
  refine ⟨512 * C^3, by pay [hC], ?_⟩
  intro ν a b L K D A u S full hL hab h hl hD hA hu he hS hb hi hr
  obtain ⟨U, hU, eu⟩ := hu.exists_buc hL
  obtain ⟨F, hF, ef⟩ := hS
  have he' := he.congr ef eu
  have hK := hl.one_le
  have hr' (t) (ht : t ∈ Ioo a b) :
      ‖F t‖ ≤ D * ‖U t‖ + K * D^2 * A / timeWeight full a t := by
    have hrt := hr t ht
    have ht' := Ioo_subset_Icc_self ht
    rw [← eu t ht', ← ef t ht'] at hrt
    exact hrt
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  rw [← eu a ha] at hi
  have high := absorb hC hK hD hA hU.norm (fun _ => norm_nonneg _) hi (by
    intro s t hs hst ht hd B hB
    have hb' := hb s ⟨hs, hst.le.trans ht⟩
    rw [← eu s ⟨hs, hst.le.trans ht⟩] at hb'
    have hsub := Icc_subset_Icc hs ht
    exact short hc (h.mono hsub) hst hd (hl.mono hsub)
      (he'.mono hsub) (hF.mono hsub) hb'
      (fun r hr => (hr' r (Ioo_subset_Ioo hs ht hr)).trans (hB r hr)))
  constructor
  · intro t ht hp
    rw [← eu t ht]
    change ‖U t‖ ≤ _
    pay [hC, hK, hD, hA, high t ht, hp]
  · intro η ε hn t ht
    rw [← eu a ha]
    have h0 : 0 ≤ bcNorm i ⇑(U a) := norm_nonneg ((U a).order (Nat.le_succ _))
    rcases le_total 1 (t-a) with hlong | hshort
    · pay [hC, hK, hD, hA, hb t ht, h0, hlong, hn.nonneg]
    rw [← eu t ht]
    have hsub := Icc_subset_Icc (le_refl a) ht.2
    refine (short_low hc (hn.mono hsub) ht.1 (he'.mono hsub) (hF.mono hsub)
      (B := 256 * C^2 * K * D^2 * A) ?_).trans (add_le_add ?_ ?_)
    · intro r hr
      have hr₀ : 0 < r-a := sub_pos.mpr hr.1
      have hw : √(r-a) ≤ timeWeight full a r := by
        have hr₁ : r-a ≤ 1 := (sub_le_sub_right hr.2.le _).trans hshort
        unfold timeWeight
        rw [min_eq_right hr₁]
        split
        · exact (Real.sqrt_le_sqrt hr₁).trans Real.sqrt_one.le
        · exact le_rfl
      have hrI := Ioo_subset_Ioo le_rfl ht.2 hr
      pay [hC, hK, hD, hA, hr₀, hw, high r (Ioo_subset_Icc_self hrI), hr' r hrI]
    · exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (by pay [hC, hn.nonneg])) h0
    · pay [hC, hK, hD, hA, sub_nonneg.mpr ht.1]
end

/-! ## Passive and active vorticity -/

variable {d i : ℕ} {L C : ℝ}

private theorem nn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i) (f : V d → E) : 0 ≤ bcNorm i f :=
  jetSupNorm_nonneg ..

theorem bcNorm_zero_order_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V d → E} (h : ∀ x, ‖f x‖ ≤ C) : bcNorm 0 f ≤ C := by
  unfold bcNorm jetSupNorm
  apply csSup_le (univ_nonempty.image _)
  rintro _ ⟨x, _, rfl⟩
  rw [jetNorm_zero_order]
  exact h _

variable {𝕜 : Type} [RCLike 𝕜]

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]

/-- Asymmetric bounds: important that a term cannot lose a derivative on both entries. -/
theorem transport_bound {B : (V d → V d 𝕜) → (V d → E) → V d → E} (hB : IsTransport B) (i : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L : ℝ}, 0 < L → ∀ {v u},
      SpatiallyPeriodic (i+1 : ℕ) L v → SpatiallyPeriodic (i+1 : ℕ) L u →
      bcNorm i (B v u) ≤ C * bcNorm i v * bcNorm (i+1) u +
        C * bcNorm (i+1) v * bcNorm i u := by
  have hsplit : ∃ A D, BUCBil 𝕜 0 1 A ∧ BUCBil 𝕜 1 0 D ∧ B = fun v u => A v u + D v u := by
    obtain ⟨Z, hZ⟩ := hB
    exact ⟨_, _, .advect, .stretch Z, hZ.eq⟩
  obtain ⟨A, D, ha, hd, rfl⟩ := hsplit
  refine ⟨max 1 (max ‖ha.lift i‖ ‖hd.lift i‖), le_max_left .., ?_⟩
  intro L hL v u hv hu
  have hi : (i : ℕ∞ω) + (0 : ℕ) ≤ ((i+1:ℕ) : ℕ∞ω) := by simp
  have ha' := hv.bil hu hL ha hi (by simp)
  have hd' := hv.bil hu hL hd (by simp) hi
  refine (ha'.bcNorm_add_le hd' hL).trans (add_le_add ?_ ?_)
  · exact (ha.bound (k := i) hL (hv.of_le hi) hu).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_left ..).trans (le_max_right ..)) (nn _ _)) (nn _ _))
  · exact (hd.bound (k := i) hL hv (hu.of_le hi)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((le_max_right ..).trans (le_max_right ..)) (nn _ _)) (nn _ _))

end

local notation "VF" => R3 → V 3 𝕜

variable (𝕜) in
private theorem source_bound [KernelTheory] (i : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {L K A : ℝ} {s : 𝕜} {H G w p : VF},
      0 < L → ‖s‖ * L ≤ K → 1 ≤ K → 0 ≤ A →
      SpatiallyPeriodic (i+1 : ℕ) L H → SpatiallyPeriodic (i+1 : ℕ) L w →
        SpatiallyPeriodic (i+1 : ℕ) L p → SpatiallyPeriodic i L G →
      bcNorm (i+1) H ≤ K → bcNorm i w ≤ K → bcNorm i p ≤ A → bcNorm i G ≤ A →
      bcNorm i (-lieTwo (H + s • biotSavart L w) p + G) ≤
        C * K^2 * bcNorm (i+1) p + C * K * (1 + bcNorm (i+1) w) * A := by
  obtain ⟨c, hc, hb⟩ := transport_bound (𝕜 := 𝕜) (d := 3) .lieTwo i
  have hbs := chamberBSC_pos
  refine ⟨32 * c * (1 + chamberBSC), by pay [hc, hbs], ?_⟩
  intro L K A s H G w p hL hLK hK hA hH hw hp hG bH bw bp bG
  have hv : SpatiallyPeriodic (i+1 : ℕ) L
    (H + s • biotSavart L w) := hH.add ((hw.biotSavart hL).smul s)
  have ht := hv.bil hp hL .lieTwo (l := i) (by simp) (by simp)
  refine (ht.neg.bcNorm_add_le hG hL).trans ?_
  change bcNorm i (-lieTwo (H + s • biotSavart L w) p) + _ ≤ _
  rw [ht.bcNorm_neg hL]
  have add (j) (hj : j ≤ i+1) :
      bcNorm j (H + s • biotSavart L w) ≤ K + ‖s‖ * (chamberBSC * L * bcNorm j w) := by
    have hw' : SpatiallyPeriodic j L w := hw.of_le (by exact_mod_cast hj)
    refine ((hH.of_le (by exact_mod_cast hj)).bcNorm_add_le ((hw'.biotSavart hL).smul s) hL).trans
      (add_le_add ((hH.bcNorm_mono hL hj).trans bH) ?_)
    refine ((hw'.biotSavart hL).bcNorm_smul hL s).trans_le ?_
    exact mul_le_mul_of_nonneg_left (hw'.bcNorm_biotSavart_le hL) (norm_nonneg _)
  pay [hb hL hv hp, add i (by omega), add (i+1) le_rfl, hL, hLK, hK, hA,
    hc, hbs, bw, bp, bG, nn (i+1) w, nn (i+1) p, nn i p]

/-- One-component inputs to the bootstrap. -/
structure Loaded (full : Bool) (i : ℕ) (a b L : ℝ) (ν : ℝ → 𝕜) (v F p : ℝ → VF)
    (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  reg : CxPer (i+1 : ℕ) L p (Icc a b)
  src : MeasPer i L F (Icc a b)
  eqn : MildVorticityEquation ν v F p (Icc a b)
  bound : ∀ t ∈ Icc a b, bcNorm i (p t) ≤ A
  budget : ∀ t ∈ Ioo a b, bcNorm i (F t) ≤ A
  initial : full = true → bcNorm (i+1) (p a) ≤ A

variable (𝕜) in
/-- Gain for an active/passive pair. Use also with p = w, in bootstrapping. -/
theorem pair_gain [KernelTheory] (i : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a b L : ℝ} {ν σ : ℝ → 𝕜}
    {H w p F G : ℝ → VF} {K A : ℝ}
    (full : Bool),
    0 < L → HistOn σ (Icc a b) → (∀ t ∈ Icc a b, ‖σ t‖ * L ≤ K) →
    a ≤ b → Diffusive ν (Icc a b) → Lower ν (Icc a b) K →
    MeasPer (i+1) L H (Icc a b) →
    (∀ t ∈ Ioo a b, bcNorm (i+1) (H t) ≤ K) →
    Loaded full i a b L ν (inducedSpeed L σ H w) F w K →
    Loaded full i a b L ν (inducedSpeed L σ H w) G p A →
    ∀ t ∈ Icc a b, 0 < timeWeight full a t →
      bcNorm (i+1) (p t) ≤ C * K^3 * A / timeWeight full a t := by
  obtain ⟨B, hb⟩ := exists_gainEstimate 𝕜 3 (V 3 𝕜) i
  have hB := hb.one_le
  obtain ⟨c, hc, hs⟩ := source_bound 𝕜 i
  refine ⟨16*c*B^2, by pay [hc, hB], ?_⟩
  intro a b L ν σ H w p F G K A full hL hσ hLK hab h hl hH bH hw hp
  have hK := hl.one_le
  have m {v : ℝ → VF} (hx : CxPer (i+1 : ℕ) L v (Icc a b)) :=
    (hx.cxRPer hL isCompact_Icc).measPer hL measurableSet_Icc
  have mv := hH.inducedSpeed (m hw.reg) hL hσ measurableSet_Icc
  let D := 16*c*B*K^2
  have rise {A' : ℝ} {S q : ℝ → VF}
      (l : Loaded full i a b L ν (inducedSpeed L σ H w) S q A')
      (hr : ∀ t ∈ Ioo a b,
        c * K^2 * bcNorm (i+1) (q t) + c * K * (1 + bcNorm (i+1) (w t)) * A' ≤
          D * bcNorm (i+1) (q t) + K * D^2 * A' / timeWeight full a t) :
      ∀ t ∈ Icc a b, 0 < timeWeight full a t →
        bcNorm (i+1) (q t) ≤ 16*c*B^2*K^3*A'/timeWeight full a t := by
    rw [show 16*c*B^2*K^3 = B*K*D by unfold D; ring]
    have f := forcing_measPer .lieTwo hL measurableSet_Icc mv l.src (m l.reg)
    refine (hb.estimate full hL hab h hl (D := D) (by unfold D; pay [hc, hB, hK])
      l.nonneg l.reg l.eqn (f.exists_buc hL measurableSet_Icc) l.bound l.initial ?_).1
    intro t ht
    have h' := Ioo_subset_Icc_self ht
    exact (hs hL (hLK t h') hK l.nonneg (hH.slice t h') (hw.reg.slice t h') (l.reg.slice t h')
      (l.src.slice t h') (bH t ht) (hw.bound t h') (l.bound t h') (l.budget t ht)).trans (hr t ht)
  -- First gain on the active vorticity with D ≍ K²: the order-(i+1) derivative
  -- landing on the velocity only costs CK² times high vorticity norm.
  have high := rise hw (by
    intro t ht
    unfold D
    pay [nn (i+1) (w t), hc, hK, hB, timeWeight_pos (full := full) ht.1,
      timeWeight_le (full := full) (a := a) (t := t)])
  -- Then on the passive field, again D ≍ K²: now we can afford the
  -- high derivative of velocity in the forcing budget CK⁵ A/r.
  refine rise hp (fun t ht => ?_)
  have hpos := timeWeight_pos (full := full) ht.1
  unfold D
  pay [nn (i+1) (p t), high t (Ioo_subset_Icc_self ht) hpos, hc, hB, hK, hp.nonneg, hpos,
    timeWeight_le (full := full) (a := a) (t := t)]

variable (𝕜) in
/-- Iteration: pay a polynomial in the constants at the preceding level. -/
theorem bootstrap_high [KernelTheory] (k : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ {a b L : ℝ} {ν σ : ℝ → 𝕜} {H F w : ℝ → VF} {K : ℝ},
    2 ≤ K → 0 < L → HistOn σ (Icc a b) → (∀ t ∈ Icc a b, ‖σ t‖ * L ≤ K) →
    a ≤ b → Diffusive ν (Icc a b) → Lower ν (Icc a b) K →
    MeasPer k L H (Icc a b) → MeasPer k L F (Icc a b) → CxPer k L w (Icc a b) →
    MildVorticityEquation ν (inducedSpeed L σ H w) F w (Icc a b) →
    bcNorm k (w a) ≤ K →
    (∀ t ∈ Icc a b, bcNorm k (H t) ≤ K) →
    (∀ t ∈ Icc a b, bcNorm k (F t) ≤ K) →
    (∀ t ∈ Icc a b, ∀ x, ‖w t x‖ ≤ K) →
    ∀ t ∈ Icc a b, bcNorm k (w t) ≤ K^c := by
  induction k with
  | zero =>
    refine ⟨1, by decide, ?_⟩
    intro a b L ν σ H F w K _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb t ht
    simpa using bcNorm_zero_order_le (hb t ht)
  | succ i ih =>
    obtain ⟨j, hj, hrec⟩ := ih
    obtain ⟨C, _, hg⟩ := pair_gain 𝕜 i
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (show (1:ℝ) < 2 by norm_num)
    refine ⟨n + j*3+j, by omega, ?_⟩
    intro a b L ν σ H F w K hK hL hσ hLK hab h hl hH hF hw he hi bH bF hb t ht
    have low {v : ℝ → VF} (hv : MeasPer (i+1) L v (Icc a b))
        (bv : ∀ t ∈ Icc a b, bcNorm (i+1) (v t) ≤ K) (t) (ht : t ∈ Icc a b) :
        bcNorm i (v t) ≤ K :=
      ((hv.slice t ht).bcNorm_mono hL (Nat.le_succ _)).trans (bv t ht)
    have mF := hF.of_le hL (Nat.le_succ i)
    have bw := hrec hK hL hσ hLK hab h hl (hH.of_le hL (Nat.le_succ i)) mF
      (hw.of_le (by simp)) he
      (((hw.slice a ⟨le_rfl, hab⟩).bcNorm_mono hL (Nat.le_succ i)).trans hi)
      (low hH bH) (low hF bF) hb
    have hKj : K ≤ K^j := le_self_pow₀ hl.one_le hj.ne'
    have hKj' : 0 ≤ K^j := hl.pos.le.trans hKj
    have bF' (s) (hs : s ∈ Ioo a b) := (low hF bF s (Ioo_subset_Icc_self hs)).trans hKj
    have ready : Loaded true i a b L ν (inducedSpeed L σ H w) F w (K^j) :=
      ⟨hKj', hw, mF, he, bw, bF', fun _ => hi.trans hKj⟩
    have high := hg true hL hσ (fun s hs => (hLK s hs).trans hKj) hab h (hl.weaken hKj)
      hH (fun s hs => (bH s (Ioo_subset_Icc_self hs)).trans hKj) ready ready t ht
    simp only [timeWeight, ↓reduceIte, div_one] at high
    rw [pow_add, pow_add, pow_mul]
    exact (high zero_lt_one).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hn.le.trans (pow_le_pow_left₀ (by norm_num) hK _))
        (pow_nonneg hKj' _)) hKj')

/-! ## Conclusion -/

theorem parabolicSmooth [KernelTheory] : SmoothCore where
  chamber_high {𝕜} _ {k} _ := by
    obtain ⟨c, _, hc⟩ := bootstrap_high 𝕜 k
    refine ⟨c, fun hK hL hLK hab h hl => ?_⟩
    rw [← inducedSpeed_one]
    exact hc hK hL (.const 1) (fun _ _ => by simpa using hLK) hab h.diffusive
      (lower_of_inv (one_le_two.trans hK) hl)
  gradient_estimate {𝕜} _ {E} _ _ _ _ := by
    obtain ⟨C, hc⟩ := exists_gainEstimate 𝕜 3 E 0
    refine ⟨C, hc.one_le, ?_⟩
    intro a b L ν u F K D A η ε hK hD hA hL hab hn hl hu hF he hb
    obtain ⟨S, hS, eq⟩ := CxRPer.exists_buc (k := 0) hF hL
    have gain (full) := hc.estimate full hL hab hn.visc.diffusive (hn.toLower hK hl) hD hA
      (hu.of_le (by decide)) ((hn.visc.classical_iff hL hF hu).mp he)
      ⟨S, hS.histOn measurableSet_Icc, eq⟩
      (fun t ht => bcNorm_zero_order_le (hb t ht))
    constructor
    · intro hr
      obtain ⟨high, low⟩ := gain false (by simp) (fun t ht => bcNorm_zero_order_le (hr t ht))
      refine ⟨fun t ht => high t (Ioc_subset_Icc_self ht) (timeWeight_pos ht.1), ?_⟩
      intro t ht x
      exact (SpatiallyPeriodic.norm_le (k := 0)
        ((hu.slice t ht).of_le (by decide)) hL x).trans (low hn t ht)
    · intro hr hi t ht
      have high := (gain true (fun _ => hi) (fun t ht => bcNorm_zero_order_le
        (by simpa only [timeWeight, ↓reduceIte, div_one] using hr t ht))).1 t ht zero_lt_one
      simpa only [timeWeight, ↓reduceIte, div_one] using high
  vorts_gradient {𝕜} _ := by
    obtain ⟨C, hc, hg⟩ := pair_gain 𝕜 0
    refine ⟨C, hc, ?_⟩
    intro a b L ν H w p K A η ε hK hA hL hLK hab hn hl hH hw hp
      he he' bH bw bp
    have hw' := hw.of_le (show (1 : ℕ∞ω) ≤ 2 by decide)
    have hv := hH.induced_of_cxPer hw' hL isCompact_Icc
    rw [← inducedSpeed_one] at he he' hv
    have high (full : Bool) (iw : full = true → bcNorm 1 (w a) ≤ K)
        (ip : full = true → bcNorm 1 (p a) ≤ A) :=
      hg full hL (.const 1) (fun _ _ => by simpa using hLK)
        hab hn.visc.diffusive (hn.toLower hK hl) (CxRPer.measPer hH hL measurableSet_Icc) bH
        ⟨zero_le_one.trans hK, hw', .zero, (hn.visc.vorts_iff hL hv .zero hw).mp he,
          fun t ht => bcNorm_zero_order_le (bw t ht),
          fun _ _ => bcNorm_zero_order_le (fun _ => norm_zero.le.trans (zero_le_one.trans hK)),
          iw⟩
        ⟨hA, hp.of_le (by decide), .zero, (hn.visc.vorts_iff hL hv .zero hp).mp he',
          fun t ht => bcNorm_zero_order_le (bp t ht),
          fun _ _ => bcNorm_zero_order_le (fun _ => norm_zero.le.trans hA),
          ip⟩
    refine ⟨fun t ht => high false (by simp) (by simp) t (Ioc_subset_Icc_self ht)
      (timeWeight_pos ht.1), ?_⟩
    intro iw ip t ht
    simpa only [timeWeight, ↓reduceIte, div_one] using
      high true (fun _ => iw) (fun _ => ip) t ht zero_lt_one

end Vorticity.Chamber

end

end OAI.Analysis.IncompressibleFlow
