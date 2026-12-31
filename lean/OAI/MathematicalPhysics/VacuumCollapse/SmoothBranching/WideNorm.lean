module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchWideNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Box

/-!
# Algebra and decay for Wide norms

This file proves summability (also smallness) from faster pointwise
decay, as used in §Iq1.1; in particular for a Schwarzschild end.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WideNorm

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology Matrix.Norms.Elementwise

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : V 3 → F} {i j k : ℕ}

public lemma scale_one_le (n : ℕ) : 1 ≤ scale n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

public lemma scale_pos (n : ℕ) : 0 < scale n :=
  zero_lt_one.trans_le (scale_one_le n)

public lemma rad_lt {n : ℕ} {x} (hx : x ∈ zone n) : rad x < 2 := by
  cases n with
  | zero => exact hx
  | succ n => exact hx.2

public lemma zone_open (n : ℕ) : IsOpen (zone n) := by
  have h := isOpen_lt (continuous_rad (n := 3)) (continuous_const (y := 2))
  cases n with
  | zero => exact h
  | succ n =>
    exact (isOpen_lt (continuous_const (y := 1/2)) continuous_rad).inter h

public abbrev scaled (n : ℕ) (f : V 3 → F) : V 3 → F :=
  fun x => f (scale n • x)

public lemma scaled_cd (hf : ContDiff ℝ j f) (n : ℕ) :
    ContDiff ℝ j (scaled n f) :=
  hf.comp (show ContDiff ℝ j (fun x : V 3 => scale n • x) by fun_prop)

public lemma scaled_norm (hf : ContDiff ℝ j f) (n : ℕ) (x : V 3) :
    ‖iteratedFDeriv ℝ j (scaled n f) x‖ =
      scale n ^ j * ‖iteratedFDeriv ℝ j f (scale n • x)‖ := by
  unfold scaled
  rw [iteratedFDeriv_comp_const_smul _ hf, norm_smul, norm_pow,
    Real.norm_of_nonneg (scale_pos n).le]

lemma measurable_energy (hf : ContDiff ℝ j f) :
    Measurable (energy j f) := by
  apply Continuous.measurable
  exact continuousOn_univ.mp (Box.continuousOn_energy (fun _ _ => hf.contDiffAt))

public lemma wtSq_zero (j w : ℕ) : wtSq j w (0 : V 3 → F) = 0 := by
  have h (x) : energy j (0 : V 3 → F) x = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [iteratedFDeriv_zero, Pi.zero_apply]
    trans (0 : ℝ≥0∞) ^ 2
    · congr 1; exact @enorm_zero (V 3 [×i]→L[ℝ] F) _ _
    · norm_num
  unfold wtSq
  simp_rw [Pi.zero_apply, show (fun _ : V 3 => (0 : F)) = 0 from rfl, h]
  simp

public lemma wtSq_mono (h : j ≤ k) (w : ℕ) (f : V 3 → F) : wtSq j w f ≤ wtSq k w f := by
  refine ENNReal.tsum_le_tsum fun n => mul_le_mul_right (lintegral_mono fun x => ?_) _
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.add_le_add_right h 1))

public lemma wideSq_zero (j : ℕ) : wideSq j 0 = 0 :=
  (congrArg₂ (· + ·) (wtSq_zero (F := Mat 3 3) j 1) (wtSq_zero (F := Mat 3 3) (j-1) 3)).trans
    (zero_add _)

public lemma wideSq_mono (h : j ≤ k) (d : Data) : wideSq j d ≤ wideSq k d :=
  add_le_add (wtSq_mono h 1 d.h) (wtSq_mono (by omega : j - 1 ≤ k - 1) 3 d.k)

lemma enorm_sq_add {G : Type} [NormedAddCommGroup G] (a b : G) :
    ‖a + b‖ₑ ^ 2 ≤ 2 * (‖a‖ₑ ^ 2 + ‖b‖ₑ ^ 2) := by
  have h : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans ?_
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)] at h'
  simpa [ENNReal.ofReal_pow (norm_nonneg _)] using h'

lemma energy_add (hf : ContDiff ℝ j f) (hg : ContDiff ℝ j g) (x : V 3) :
    energy j (f + g) x ≤ 2 * (energy j f x + energy j g x) := by
  unfold energy
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : (i : ℕ∞ω) ≤ j := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [iteratedFDeriv_add_apply ((hf.of_le hi').contDiffAt) ((hg.of_le hi').contDiffAt)]
  exact enorm_sq_add _ _

public lemma wtSq_add (hf : ContDiff ℝ j f) (hg : ContDiff ℝ j g) (w : ℕ) :
    wtSq j w (f + g) ≤ 2 * (wtSq j w f + wtSq j w g) := by
  rw [wtSq, wtSq, wtSq, ← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← mul_add, mul_left_comm]
  apply mul_le_mul_right
  rw [← lintegral_add_left (measurable_energy (scaled_cd hf n)),
    ← lintegral_const_mul' 2 _ (by norm_num)]
  exact lintegral_mono (energy_add (scaled_cd hf n) (scaled_cd hg n))

public lemma wideSq_add {d e : Data} (hd : ContDiff ℝ j d) (he : ContDiff ℝ j e) :
    wideSq j (d + e) ≤ 2 * (wideSq j d + wideSq j e) := by
  have h : (↑(j-1) : ℕ∞ω) ≤ j := by exact_mod_cast Nat.sub_le j 1
  unfold wideSq
  rw [add_add_add_comm, mul_add]
  exact add_le_add (wtSq_add hd.fst he.fst 1)
    (wtSq_add (hd.snd.of_le h) (he.snd.of_le h) 3)

public def decayConst (j : ℕ) : ℝ≥0∞ :=
  (∑' n, ENNReal.ofReal (scale n ^ (-0.2 : ℝ))) *
    (volume {x : V 3 | rad x ≤ 2} * (j + 1))

public lemma const_finite (j : ℕ) : decayConst j < ⊤ := by
  refine ENNReal.mul_lt_top (Summable.tsum_ofReal_lt_top ?_) (ENNReal.mul_lt_top
    ((isCompact_rad_le 2).measure_lt_top) (by finiteness))
  have hr : (2 : ℝ) ^ (-0.2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num) (by norm_num)
  refine (summable_nat_add_iff 1).mp ((summable_geometric_of_lt_one
    (by positivity) hr).congr fun n => ?_)
  rw [scale, ← Real.rpow_mul_natCast (by norm_num), mul_comm,
    Real.rpow_natCast_mul (by norm_num)]

/-- Sufficient decay rate at doubled weight `w`. The normalized
squared density is then O(scale^(-0.2)), geometrically summable. -/
@[expose] public def decayRate (w : ℕ) : ℝ := (w + 0.2 : ℝ) / 2

lemma profile_energy {n : ℕ} {x : V 3} {w : ℕ} {B : ℝ}
    (h : ∀ i ≤ j, scale n ^ decayRate w * ‖iteratedFDeriv ℝ i (scaled n f) x‖ ≤ B) :
    ENNReal.ofReal (scale n ^ decayRate w) ^ 2 * energy j (scaled n f) x ≤
      (j + 1) * ENNReal.ofReal B ^ 2 := by
  rw [energy, Finset.mul_sum]
  refine le_trans (b := ∑ _ ∈ Finset.range (j+1), ENNReal.ofReal B ^ 2)
    (Finset.sum_le_sum ?_) (by simp)
  intro i hi
  have h' := ENNReal.ofReal_le_ofReal (h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (scale_pos n).le _), ofReal_norm] at h'
  rw [← mul_pow]
  exact pow_le_pow_left' h' _

public lemma wtSq_profile {w : ℕ} {B : ℝ}
    (h : ∀ n, ∀ x ∈ zone n, ∀ i ≤ j,
      scale n ^ decayRate w * ‖iteratedFDeriv ℝ i (scaled n f) x‖ ≤ B) :
    wtSq j w f ≤ decayConst j * ENNReal.ofReal B ^ 2 := by
  rw [decayConst, mul_assoc, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun n => ?_
  have hp := scale_pos n
  have hh : scale n ^ w = scale n ^ (-0.2 : ℝ) * (scale n ^ decayRate w) ^ 2 := by
    rw [← Real.rpow_natCast _ w, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    congr 1
    push_cast
    unfold decayRate
    ring
  rw [← ENNReal.ofReal_pow hp.le, hh, ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _),
    ENNReal.ofReal_pow (Real.rpow_nonneg hp.le _), mul_assoc]
  apply mul_le_mul_right
  rw [← lintegral_const_mul' _ _ (by finiteness)]
  refine le_trans (setLIntegral_mono' (zone_open n).measurableSet (fun _ hx => profile_energy (h n _ hx))) ?_
  rw [setLIntegral_const, mul_comm, ← mul_assoc]
  exact mul_le_mul_left (mul_le_mul_left (measure_mono (fun _ hx => (rad_lt hx).le)) _) _

public lemma scale_le {n x} (hx : x ∈ zone n) : scale n ≤ 2 * (1 + rad (scale n • x)) := by
  rw [rad_smul, abs_of_pos (scale_pos n)]
  cases n with
  | zero =>
    simp only [scale, one_mul]
    linarith [rad_nonneg x]
  | succ n =>
    have h : 1/2 < rad x := hx.1
    linarith [mul_le_mul_of_nonneg_left h.le (scale_pos (n+1)).le]

public def decayBound (j w : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  decayConst j * ENNReal.ofReal (2 ^ (decayRate w + j) * δ) ^ 2

public lemma wtSq_decay_real {q δ : ℝ} {w : ℕ}
    (hδ : 0 ≤ δ) (hf : ContDiff ℝ j f)
    (h : ∀ i ≤ j, ∀ x, (1 + rad x) ^ (q + i) * ‖iteratedFDeriv ℝ i f x‖ ≤ δ)
    (hw : decayRate w ≤ q) :
    wtSq j w f ≤ decayBound j w δ := by
  refine wtSq_profile fun n x hx i hi => ?_
  rw [scaled_norm (hf.of_le (by exact_mod_cast hi)), ← mul_assoc, ← Real.rpow_natCast,
    ← Real.rpow_add (scale_pos n)]
  have : 0 ≤ decayRate w := by unfold decayRate; positivity
  apply le_trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (scale_pos n).le (scale_le hx) (by positivity)) (norm_nonneg _))
  have h1 : 1 ≤ 1 + rad (scale n • x) := le_add_of_nonneg_right (rad_nonneg _)
  rw [Real.mul_rpow (by norm_num) (zero_le_one.trans h1), mul_assoc]
  have h2 := Real.rpow_le_rpow_of_exponent_le h1 (add_le_add_left hw (i : ℝ))
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans (h i hi _)) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (add_le_add_right (by exact_mod_cast hi) _)) hδ)

public lemma wtSq_decay {w q : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hf : ContDiff ℝ j f)
    (h : ∀ i ≤ j, ∀ x, (1 + rad x) ^ (i + q) * ‖iteratedFDeriv ℝ i f x‖ ≤ δ)
    (hw : w + 1 = q * 2) : wtSq j w f ≤ decayBound j w δ := by
  refine wtSq_decay_real (q := q) hδ hf ?_ ?_
  · intro i hi x
    rw [add_comm (q : ℝ), ← Nat.cast_add, Real.rpow_natCast]
    exact h i hi x
  · unfold decayRate
    linarith only [show (w : ℝ) + 1 = q * 2 by exact_mod_cast hw]

lemma decays_le {d : Data} {δ : ℝ} (hδ : 0 ≤ δ) (hd : ContDiff ℝ j d) (h : d.Decays j δ) :
    wideSq j d ≤ decayBound j 1 δ + decayBound (j-1) 3 δ := by
  have hj : (↑(j-1) : ℕ∞ω) ≤ j := by exact_mod_cast Nat.sub_le j 1
  exact add_le_add
    (wtSq_decay hδ hd.fst h.h rfl)
    (wtSq_decay hδ (hd.snd.of_le hj) (fun i hi => h.k i (by omega)) rfl)

public lemma tendsto_bound (j w : ℕ) : Tendsto (decayBound j w) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h1 := ENNReal.tendsto_ofReal (h.const_mul (2 ^ (decayRate w + j)))
  have h2 := ENNReal.Tendsto.pow (n := 2) h1
  have h3 := ENNReal.Tendsto.const_mul h2 (.inr (const_finite j).ne)
  rw [mul_zero, ENNReal.ofReal_zero, zero_pow (by decide), mul_zero] at h3
  exact h3

public lemma decays_small (j : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ > 0, ∀ d : Data, ContDiff ℝ j d → d.Decays j δ → wideSq j d < ε := by
  have h := (tendsto_bound j 1).add (tendsto_bound (j-1) 3)
  rw [zero_add] at h
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hb⟩ := (hp.and (h.eventually (gt_mem_nhds hε))).exists
  exact ⟨δ, hδ, fun _ hd hd' => (decays_le hδ.le hd hd').trans_lt hb⟩

/-
To handle the static end, factor the field after radial inversion
of scale as a smooth profile times the expected power. Derivative
control then follows uniformly by ordinary compact-set bounds.
-/

lemma family {p : ℝ → V 3 → F} {x : ℝ × V 3} {l : ℕ∞ω}
    (hp : ContDiffAt ℝ (l + i) (Function.uncurry p) x) :
    ContDiffAt ℝ l (fun z : ℝ × V 3 => iteratedFDeriv ℝ i (p z.1) z.2) x := by
  induction i generalizing l with
  | zero =>
    rw [Nat.cast_zero, add_zero] at hp
    exact hp.continuousLinearMap_comp
      (continuousMultilinearCurryFin0 ℝ (V 3) F).symm.toLinearIsometry.toContinuousLinearMap
  | succ i ih =>
    rw [Nat.cast_succ, add_comm _ 1, ← add_assoc] at hp
    have h1 := ih hp
    have h2 : ContDiffAt ℝ (l+1) (fun z : (ℝ × V 3) × V 3 =>
        iteratedFDeriv ℝ i (p z.1.1) z.2) (x, x.2) :=
      h1.comp (f := fun z : (ℝ × V 3) × V 3 => (z.1.1, z.2)) (x, x.2)
        ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
    have h3 := ContDiffAt.fderiv_succ
      (f := fun z : ℝ × V 3 => iteratedFDeriv ℝ i (p z.1)) h2 contDiffAt_snd
    exact h3.continuousLinearMap_comp
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i+1) => V 3) F).symm.toLinearIsometry.toContinuousLinearMap

lemma power_decay {p : ℝ → V 3 → F} (q : ℕ) {R : ℝ}
    (hf : ContDiff ℝ i f)
    (hp : ∀ z : ℝ × V 3, z.2 ≠ 0 → ContDiffAt ℝ i (Function.uncurry p) z)
    (ht : ∀ (s : ℝ) (y : V 3), 0 < s → R < rad (s • y) →
      (s^q) • f (s • y) = p s⁻¹ y) :
    ∃ B : ℝ, ∀ x, (1 + rad x) ^ (i+q) * ‖iteratedFDeriv ℝ i f x‖ ≤ B := by
  have hc := hf.continuous_iteratedFDeriv (m := i) le_rfl
  have hc' : Continuous (fun x => (1 + rad x) ^ (i+q) * ‖iteratedFDeriv ℝ i f x‖) :=
    ((continuous_const.add continuous_rad).pow _).mul hc.norm
  obtain ⟨A, hA⟩ := (isCompact_rad_le (max 1 R)).bddAbove_image hc'.continuousOn
  let K := {y : V 3 | (1/2 : ℝ) ≤ rad y ∧ rad y ≤ 1}
  have hk : IsCompact K :=
    (isCompact_rad_le 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_rad).inter (isClosed_le continuous_rad continuous_const))
      (fun _ h => h.2)
  have hcK : ContinuousOn (fun z : ℝ × V 3 => iteratedFDeriv ℝ i (p z.1) z.2)
      (Icc 0 1 ×ˢ K) := by
    intro z hz
    apply (family (l := 0) ?_).continuousAt.continuousWithinAt
    rw [zero_add]
    exact hp z (rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hz.2.1))
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hk).bddAbove_image hcK.norm
  refine ⟨max A B, fun x => ?_⟩
  rcases le_or_gt (rad x) (max 1 R) with hx | hx
  · exact (hA ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  obtain ⟨hx, hxR⟩ := max_lt_iff.mp hx
  let s := 1 + rad x
  let y := s⁻¹ • x
  have hs1 : 1 ≤ s := by dsimp [s]; linarith only [hx]
  have hs : 0 < s := zero_lt_one.trans_le hs1
  have hsy : s • y = x := smul_inv_smul₀ hs.ne' _
  have hy : y ∈ K := by
    have h : s * rad y = rad x := by
      simpa only [abs_of_pos hs, hsy] using (rad_smul s y).symm
    constructor
    · apply le_of_mul_le_mul_left _ hs
      rw [h]; dsimp [s]; linarith only [hx]
    · apply le_of_mul_le_mul_left _ hs
      rw [h]; dsimp [s]; linarith only [hx]
  have hyR : R < rad (s • y) := by rwa [hsy]
  have he : ((s^q) • (fun z => f (s • z))) =ᶠ[𝓝 y] p s⁻¹ := by
    have hcS : Continuous (fun z : V 3 => rad (s • z)) :=
      continuous_rad.comp (by fun_prop)
    exact ((hcS.tendsto y).eventually (lt_mem_nhds hyR)).mono (fun z hz => ht s z hs hz)
  have hcd : ContDiff ℝ i (fun z => f (s • z)) := by fun_prop
  have hd := (he.iteratedFDeriv ℝ i).eq_of_nhds
  rw [iteratedFDeriv_const_smul_apply hcd.contDiffAt, iteratedFDeriv_comp_const_smul _ hf] at hd
  beta_reduce at hd
  rw [hsy, smul_smul] at hd
  have h : ‖iteratedFDeriv ℝ i (p s⁻¹) y‖ ≤ B :=
    hB ⟨(s⁻¹, y), ⟨⟨(inv_pos.mpr hs).le, inv_le_one_of_one_le₀ hs1⟩, hy⟩, rfl⟩
  rw [← hd, ← pow_add, add_comm q, norm_smul,
      Real.norm_of_nonneg (pow_nonneg hs.le _)] at h
  exact h.trans (le_max_right _ _)

def shape (m τ : ℝ) (y : V 3) : Mat 3 3 :=
  let c := m / (2 * rad y)
  (c * (2 + τ * c) * ((1 + τ * c)^2 + 1)) • 1

lemma shape_cd (m : ℝ) (z : ℝ × V 3) (hz : z.2 ≠ 0) :
    ContDiffAt ℝ i (Function.uncurry (shape m)) z := by
  have hrad : ContDiffAt ℝ i (fun t : ℝ × V 3 => rad t.2) z :=
    (contDiffAt_rad hz).comp z contDiffAt_snd
  have hne : 2 * rad z.2 ≠ 0 := mul_ne_zero (by norm_num) (rad_eq_zero.not.mpr hz)
  have hc : ContDiffAt ℝ i (fun t : ℝ × V 3 => m / (2 * rad t.2)) z :=
    contDiffAt_const.div (contDiffAt_const.mul hrad) hne
  have h := contDiffAt_fst.mul hc
  exact ((hc.mul (contDiffAt_const.add h)).mul
    (((contDiffAt_const.add h).pow 2).add contDiffAt_const)).smul contDiffAt_const

lemma shape_eq (m : ℝ) {s : ℝ} (hs : 0 < s) (y : V 3) :
    s • ((Data.schwarzschild m (s • y)).1 - 1) = shape m s⁻¹ y := by
  let c := m / (2 * rad y)
  have h : m / (2 * rad (s • y)) = s⁻¹ * c := by
    rw [rad_smul, abs_of_pos hs, mul_left_comm, div_eq_mul_inv, mul_inv_rev]
    dsimp [c]
    rw [div_eq_mul_inv]; ring
  change s • ((1 + m / (2 * rad (s • y))) ^ 4 • (1 : Mat 3 3) - 1) =
    (c * (2 + s⁻¹ * c) * ((1 + s⁻¹ * c)^2 + 1)) • 1
  let a := s⁻¹ * c
  have hh : s * ((1 + a) ^ 4 - 1) = c * (2 + a) * ((1+a)^2 + 1) := by
    have hsa : s * a = c := by simp [a, hs.ne']
    conv_rhs => lhs; lhs; rw [← hsa]
    ring
  rw [h, ← hh, ← smul_smul, sub_smul, one_smul]

public lemma decay_all {p : ℝ → V 3 → F} (q : ℕ) {R : ℝ}
    (hf : ContDiff ℝ j f)
    (hp : ∀ z : ℝ × V 3, z.2 ≠ 0 → ContDiffAt ℝ j (Function.uncurry p) z)
    (ht : ∀ (s : ℝ) (y : V 3), 0 < s → R < rad (s • y) →
      (s^q) • f (s • y) = p s⁻¹ y) :
    ∃ B : ℝ, ∀ i ≤ j, ∀ x, (1 + rad x) ^ (i+q) * ‖iteratedFDeriv ℝ i f x‖ ≤ B := by
  have h (i : Fin (j+1)) : ∃ B : ℝ, ∀ x,
      (1 + rad x) ^ (i.val + q) * ‖iteratedFDeriv ℝ i.val f x‖ ≤ B := by
    have hi : (↑i.val : ℕ∞ω) ≤ j := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    exact power_decay q (hf.of_le hi) (fun z hz => (hp z hz).of_le hi) ht
  choose C hC using h
  obtain ⟨B, hB⟩ := (finite_range C).bddAbove
  refine ⟨B, fun i hi x => ?_⟩
  exact (hC ⟨i, Nat.lt_succ_iff.mpr hi⟩ x).trans (hB (mem_range_self _))

public lemma static_decay {d : Data} {m R : ℝ} (hd : ContDiff ℝ j d) (hs : d.StaticEnd m R) :
    ∃ δ ≥ 0, (d - Data.euclidean).Decays j δ := by
  let e := d - Data.euclidean
  have he : ContDiff ℝ j e := hd.sub contDiff_const
  have hh (s : ℝ) (y : V 3) (hs' : 0 < s) (hr : R < rad (s • y)) :
      (s^1) • e.h (s • y) = shape m s⁻¹ y := by
    change (s^1) • ((d (s • y)).1 - 1) = _
    rw [pow_one, hs _ hr.le, shape_eq _ hs']
  have hk (s : ℝ) (y : V 3) (_ : 0 < s) (hr : R < rad (s • y)) :
      (s^2) • e.k (s • y) = 0 := by
    change (s^2) • ((d (s • y)).2 - 0) = _
    rw [sub_zero, hs _ hr.le]
    exact smul_zero _
  obtain ⟨A, hA⟩ := decay_all 1 he.fst (shape_cd m) hh
  obtain ⟨B, hB⟩ := decay_all 2 he.snd (p := fun _ _ => 0) (fun _ _ => contDiffAt_const) hk
  exact ⟨max (max A B) 0, le_max_right _ _,
    fun i hi x => (hA i hi x).trans ((le_max_left A B).trans (le_max_left _ _)),
    fun i hi x => (hB i hi x).trans ((le_max_right A B).trans (le_max_left _ _))⟩

public lemma bound_finite (j w : ℕ) (δ : ℝ) : decayBound j w δ < ⊤ :=
  ENNReal.mul_lt_top (const_finite _) (by finiteness)

public lemma static_finite {d : Data} {m R : ℝ} (hd : ContDiff ℝ j d) (hs : d.StaticEnd m R) :
    wideSq j (d - Data.euclidean) < ⊤ := by
  obtain ⟨δ, hδ, h⟩ := static_decay hd hs
  exact (decays_le hδ (hd.sub contDiff_const) h).trans_lt
    (ENNReal.add_lt_top.mpr ⟨bound_finite _ _ _, bound_finite _ _ _⟩)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WideNorm
