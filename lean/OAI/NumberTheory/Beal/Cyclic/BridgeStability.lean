module

public import OAI.NumberTheory.Beal.Cyclic.BridgeFrame
public import OAI.NumberTheory.Beal.Cyclic.Global
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Bridge

open Spectral Weighted NumberField OAI.NumberTheory.Transcendence.Arith
open Filter Topology Real
open scoped ComplexConjugate Matrix BigOperators

variable {K : Type} [Field K] [NumberField K]

private lemma log_step {x : ℝ} (hx : 0 < x) :
    log (x+1) - log x ≤ (x⁻¹ + (x+1)⁻¹) / 2 := by
  rw [← log_div (by positivity) hx.ne']
  refine (self_le_sinh_iff.mpr (log_nonneg ((one_le_div hx).mpr (by linarith)))).trans ?_
  rw [sinh_log (by positivity)]
  exact le_of_eq (by field_simp; ring)

private lemma euler_lower : 0.57713 ≤ eulerMascheroniConstant := by
  let f (n : ℕ) := (harmonic n : ℝ) - log n - (n:ℝ)⁻¹/2
  have h : Tendsto f atTop (𝓝 eulerMascheroniConstant) := by
    simpa using tendsto_harmonic_sub_log.sub
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).div_const 2)
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop 32] with n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have hh : 4.058495 ≤ (harmonic 32 : ℝ) := by norm_num
    have hl := log_pow (2:ℝ) 5
    norm_num at hl
    dsimp only [f]; rw [Nat.cast_ofNat]
    linarith only [hh, hl, log_two_lt_d9]
  | succ n hn ih =>
    refine ih.trans ?_
    have hn' : 0 < n := by omega
    dsimp only [f]
    rw [harmonic_succ]
    push_cast
    linear_combination log_step (x := n) (by positivity)

private lemma log_lower : 1.83787 ≤ log (2 * π) := by
  have h : log ((2:ℝ)^37 * (1+0.08743)) ≤ log ((2 * π)^14) :=
    log_le_log (by positivity)
      ((show _ ≤ (6.28318:ℝ)^14 by norm_num).trans
        (pow_le_pow_left₀ (by positivity) (by linarith [pi_gt_d6]) _))
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at h
  linarith only [h, log_two_gt_d9, le_log_one_add_of_nonneg (x := 0.08743) (by norm_num)]

private lemma budget_lower {q : ℝ} (hq : 1 < q) :
    2 * (freq q hq).len + 4 * theta (freq q hq) ≤ budget q := by
  simp [freq, Band.len, theta, budget]
  rw [log_mul (by positivity) (by positivity), log_exp]
  linarith only [log_lower, euler_lower]

private lemma width_eq {q : ℝ} (hq : 1 < q) : (freq q hq).width = q - 1 := by
  simp [freq, Band.width]

private def depth (A : Flag) (y : Fin 2 → K) (v : FinPlace K) : ℝ :=
  -log (v.abv (A.cross y)) - delta v y

variable {y : Fin 2 → K}

private lemma depth_nonneg (A : Flag) (hA : A.cross y ≠ 0) (v : FinPlace K) :
    0 ≤ depth A y v :=
  sub_nonneg.mpr (neg_le_neg (log_le_log (v.abv.pos hA) (A.abv_cross_le ..)))

private lemma total_depth (s : Shape) (A : Flag) (hA : A.cross y ≠ 0) (hy : y ≠ 0) :
    ∃ D, Weighted.Total (depth A y) D ∧ D ≤ ht s y / 2 + s.penalty A := by
  refine ⟨_, (total_log (A.cross y)).neg.sub (total_wsum (finite_delta y)), ?_⟩
  have h (σ : K →+* ℂ) : log ‖σ (A.cross y)‖ ≤ log (size s σ y) / 2 + s.penalty A := by
    have hw : ‖σ (A.cross y)‖^2 ≤ s.Q (fun k ↦ A.α k) * size s σ y := by
      rw [A.map_cross]
      exact s.wedge_le (fun i ↦ A.α i) (fun i ↦ σ (y i))
    have hl := log_le_log (pow_pos (norm_pos_iff.mpr ((map_ne_zero σ).mpr hA)) 2) hw
    rw [log_pow, log_mul (s.Q_pos A.α_ne_zero).ne' (size_pos s σ hy).ne'] at hl
    rw [s.penalty_eq]
    rw [Nat.cast_ofNat] at hl; linear_combination hl / 2
  have he := Finset.expect_le_expect (s := Finset.univ) (fun σ _ ↦ h σ)
  rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
    ← Finset.expect_div] at he
  unfold ht
  linarith only [he]

private lemma depth_ge (A B : Flag) (hA : A.cross y ≠ 0)
    {z : Fin 2 → K} (hz : z ≠ 0) (ha : A.cross z = 0) (hb : B.cross z = 0)
    (v : FinPlace K) (hf : B.Fits v y) :
    B.c ≤ depth A y v := by
  let a : Fin 2 → K := fun i ↦ A.α i
  have hz' : z = A.pivot z • a := funext fun i ↦ by
    simpa only [ha, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul, a] using A.coords z i
  have hp : A.pivot z ≠ 0 := fun he ↦ hz (by rw [hz', he, zero_smul])
  rw [hz', B.cross_smul] at hb
  have hu (i) : (A.α i : K) = B.pivot a * B.α i := by
    simpa only [show B.cross a = 0 from (mul_eq_zero.mp hb).resolve_left hp,
      zero_mul, add_zero] using B.coords a i
  have he : A.cross y = B.pivot a * B.cross y := by
    rw [Flag.cross, hu, hu, mul_assoc, mul_assoc, ← mul_sub, Flag.cross]
  have hx : v.abv (A.cross y) ≤ v.abv (B.cross y) := by
    have hc (i) : v.abv (a i) ≤ 1 := (v.isNonarchimedean.apply_intCast_le_one (map_zero_le v.abv 1) (map_one v.abv) v.abv.map_neg)
    rw [he, map_mul]
    exact mul_le_of_le_one_left (v.abv.nonneg _)
      ((B.abv_pivot_le ..).trans (max_le (hc _) (hc _)))
  have hl := log_le_log (v.abv.pos hA) (hx.trans hf.abv_cross)
  rw [log_mul (by positivity) (v.abv.pos hf.1).ne', log_exp] at hl
  rw [depth, hf.delta_eq]
  linear_combination hl

structure Admissible (s : Shape) (q : ℝ) (hq : 1 < q)
    (y : Fin 2 → K) (F : FinPlace K → Flag) (g : FinPlace K → ℝ) : Prop where
  fits : ∀ v, (F v).Fits v y
  cross : ∀ v, 0 < (F v).w → (F v).cross y ≠ 0
  credible : ∀ v, Credible (F v) (s.penalty (F v)) q hq (g v)
  finite : ∀ᶠ v in cofinite, (F v).Null

namespace Admissible

variable {s : Shape} {q : ℝ} {hq : 1 < q} {F : FinPlace K → Flag} {g : FinPlace K → ℝ}

private lemma exp_factor {H σ : ℝ} (hH : 8 ≤ H) (hσ : 0 ≤ σ) :
    exp (-σ / 2) * (H / 2 + σ) ≤ H / 2 := by
  have hH' : 4 ≤ H := by linarith
  have hH'' : 0 ≤ H := by linarith
  rw [neg_div, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  linear_combination (σ / 4) * hH' + (H / 2) * add_one_le_exp (σ / 2)

open scoped Classical

private lemma line_le (h : Admissible s q hq y F g)
    (hy : y ≠ 0) {H : ℝ} (hH : 8 ≤ H) (hh : ht s y ≤ H)
    (z : Fin 2 → K) (hz : z ≠ 0) :
    ∃ l ≤ sqrt q * (H / 2), Weighted.Total
      (fun v ↦ if (F v).cross z = 0 then (F v).w else 0) l := by
  let f v := if (F v).cross z = 0 then (F v).w else 0
  have ht : Weighted.Total f (wsum f) := total_wsum' (by
    filter_upwards [h.finite] with v hv
    simp [f, hv.1])
  refine ⟨_, ?_, ht⟩
  let S : Set (FinPlace K) := {v | (F v).cross z = 0 ∧ 0 < (F v).w}
  have ho (v) (hv : v ∉ S) : f v ≤ 0 := by
    dsimp only [f]
    split
    · exact not_lt.mp (fun hp ↦ hv ⟨by assumption, hp⟩)
    · exact le_rfl
  by_cases hem : ¬S.Nonempty
  · have hH' : 0 ≤ H := by linarith
    exact (ht.le total_zero (fun v ↦ ho v (fun hv ↦ hem ⟨v, hv⟩))).trans (by positivity)
  have hf : S.Finite :=
    (eventually_cofinite.mp h.finite).subset (fun v hv hn ↦ hv.2.ne' hn.1)
  obtain ⟨w, ⟨hw, hp⟩, hw'⟩ :=
    Set.exists_min_image S (fun v ↦ s.penalty (F v)) hf (not_not.mp hem)
  obtain ⟨D, hD, hle⟩ := total_depth s (F w) (h.cross w hp) hy
  let σ := s.penalty (F w)
  refine (ht.le (hD.mul (sqrt q * exp (-σ / 2))) ?_).trans ?_
  · intro v
    have hd := depth_nonneg (F w) (h.cross w hp) v
    by_cases hv : v ∈ S
    · simp only [f, ite_eq_left hv.1]
      refine (h.credible v).bound_w.trans ?_
      have := (F v).c_nonneg
      gcongr
      · exact hw' v hv
      · exact depth_ge _ _ (h.cross w hp) hz hw hv.1 v (h.fits v)
    exact (ho v hv).trans (by positivity)
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    apply le_trans _ (exp_factor hH ((h.credible w).nonneg hp))
    exact mul_le_mul_of_nonneg_left (hle.trans (by gcongr)) (exp_pos _).le

private lemma stable_of_large (h : Admissible s q hq y F g) (hy : y ≠ 0)
    {H W : ℝ} (hH : 8 ≤ H) (hh : ht s y ≤ H)
    (hw : Weighted.Total (fun v ↦ (F v).w) W)
    (hl : sqrt q * H + 2 * (q - 1) < W) :
    Stable (freq q hq) F := by
  refine ⟨W / 2 - sqrt q * (H / 2), ?_, fun z hz ↦ ?_⟩
  · rw [width_eq]; linarith only [hl]
  obtain ⟨l, hle, ht⟩ := h.line_le hy hH hh z hz
  apply (sub_le_sub_left hle (W / 2)).trans
  apply le_of_eq
  rw [← ((hw.div 2).sub ht).eq]
  exact finsum_congr fun v ↦ by dsimp only; split <;> ring

private lemma small_bound {q H W : ℝ} (hq : 1 < q) (hH : 8 ≤ H)
    (hW : W ≤ sqrt q * H + 2 * (q - 1)) :
    2 * (1 - 1 / sqrt q) * W ≤ (q - 1) * H := by
  obtain ⟨r, hr, hr', hrq⟩ : ∃ r : ℝ, r = sqrt q ∧ 1 < r ∧ q = r^2 :=
    ⟨_, rfl, (lt_sqrt zero_le_one).mpr (by linarith), (sq_sqrt (by linarith)).symm⟩
  have hr0 : 0 < r := by linarith
  rw [← hr, hrq] at hW ⊢
  rw [one_sub_div hr0.ne', ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hr0]
  have : 0 < r - 1 := by linarith
  linear_combination 2 * (r - 1) * hW + (r - 1)^2 * r * hH + 4 * (r - 1)^2 * hr'.le

/-- Global bound for admissible frame data with no stability hypothesis. -/
theorem bound [IsGalois ℚ K] [IsTotallyComplex K]
    (h : Admissible s q hq y F g) (hsi : SpectralInequality)
    {H L G : ℝ} (hy : Framed s y L) (hH : 8 ≤ H) (hh : ht s y ≤ H)
    (hg : Weighted.Total g G) :
    G ≤ H + max 0 (log L + budget q) := by
  have hq' : 0 < q - 1 := sub_pos.mpr hq
  let W := wsum (fun v ↦ (F v).w)
  have hw : Weighted.Total (fun v ↦ (F v).w) W :=
    total_wsum' (h.finite.mono fun v hv ↦ hv.1)
  rcases le_or_gt W (sqrt q * H + 2 * (q - 1)) with hW | hW
  · apply le_trans _ (le_add_of_nonneg_right (le_max_left ..))
    exact le_of_mul_le_mul_left
      (((hg.mul _).le (hw.mul _) (fun v ↦ (h.credible v).bound_g)).trans
        (small_bound hq hH hW)) hq'
  have hu := stable_le hsi (freq q hq) F hy
    (h.stable_of_large hy.ne_zero hH hh hw hW) h.finite h.fits
  rw [width_eq] at hu
  apply le_of_mul_le_mul_left _ hq'
  refine (((hg.mul _).le (total_wsum' ?_) (fun v ↦ (h.credible v).gain)).trans hu).trans ?_
  · filter_upwards [h.finite] with v hv
    simp [hv.1, hv.psi_eq_zero]
  · apply mul_le_mul_of_nonneg_left _ hq'.le
    linear_combination hh + budget_lower hq + le_max_right 0 (log L + budget q)

end Admissible
end OAI.NumberTheory.Beal.Cyclic.Bridge
