module

public import OAI.NumberTheory.Langlands.Arch.DecayIntegral.Integral
public import OAI.NumberTheory.Langlands.IwasawaWeight
import OAI.NumberTheory.Langlands.MGL.BinaryK
import OAI.NumberTheory.Langlands.MGL.BinaryLemmas
import OAI.NumberTheory.Langlands.MGL.BasicLemmas
import OAI.NumberTheory.Langlands.MaxK

/-!
# Absolute estimates for balanced Rankin-Selberg integrals

At a real part t bigger than the sum of decay exponents, we can pay the cost
of (determinant modulus × diagonal weight) to power t by the rapid estimates
in simple ratios, and the Schwartz estimate for row tests in equal ranks.

After cancellation we are left with some negative power of the weight times the
Borel modulus, which is integrable on N\G.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.RSBound

open MGL RS
open scoped SchwartzMap

attribute [local instance low] archAlgebra

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  {n : ℕ}

abbrev D (u : unip n K) (a : Fin n → Kˣ) (k : maxK n K) : MGL n K :=
  u.val * diag a * k.val

section

variable (u : unip n K) (a : Fin n → Kˣ) (k : maxK n K)

lemma detNorm_D : detNorm (D u a k) = ∏ i, uvol (a i) := by
  rw [D, map_mul, detNorm_of_mem_maxK k.2, mul_one]
  change uvol (det (u.val * diag a)) = _
  rw [map_mul, det_of_mem_unip u.2, one_mul, det_diag, map_prod]

/-- If each entry modulus is ≤ R we can pay via a power of R. -/
lemma cost {R t : ℝ} (hR : 1 ≤ R) (ha : ∀ i, uvol (a i) ≤ R)
    (ht : 0 ≤ t) {N : ℕ} (hN : t ≤ N) :
    detNorm (D u a k)^t * diagWeight a ^ t ≤ R ^ (2*n*N) := by
  suffices h : detNorm (D u a k) * diagWeight a ≤ R ^ (2*n) by
    rw [← Real.mul_rpow (detNorm_pos _).le (diagWeight_pos _).le, pow_mul _ (2*n),
      ← Real.rpow_natCast _ N]
    exact (Real.rpow_le_rpow (mul_nonneg (detNorm_pos _).le (diagWeight_pos _).le)
      h ht).trans (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hR) hN)
  rw [detNorm_D, diagWeight, ← Finset.prod_mul_distrib, pow_mul, show (R^2)^n = ∏ _ : Fin n, R^2 by simp]
  refine Finset.prod_le_prod₀ ?_ ?_
  · exact fun i _ => mul_nonneg (uvol_pos _).le
      ((uvol_pos _).le.trans (le_max_left ..))
  · intro i _
    rw [mul_max_of_nonneg _ _ (uvol_pos _).le, mul_inv_cancel₀ (uvol_pos _).ne']
    exact max_le (by rw [← sq]; exact pow_le_pow_left₀ (uvol_pos _).le (ha _) _)
      (one_le_pow₀ hR)

lemma row (i : Fin n) :
    uvol (a i) ≤ ratios a ^ n *
      (((n : ℝ)+1) * (1+‖lastRow (D u a k)‖)) ^ absDegree K := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let j := Fin.last n
    rw [← div_mul_cancel (a i) (a j), map_mul]
    refine mul_le_mul (le_ratios_pow _ (Fin.le_last _)) ?_ (uvol_pos _).le
      (pow_nonneg (ratios_pos _).le _)
    rw [uvol_eq_modulus, coe_modulus]
    apply pow_le_pow_left₀ (norm_nonneg _)
    let r := lastRow (D u a k)
    let m := (k.val⁻¹).val
    have he : (a j : K) = ∑ t, r t * m t j := by
      change _ = Matrix.vecMul r m j
      rw [show Matrix.vecMul r m = lastRow (u.val * diag a) by
        unfold r m D; rw [← lastRow_mul, mul_inv_cancel_right]]
      rw [lastRow_apply, Units.val_mul, val_diag, Matrix.mul_diagonal,
        diag_of_mem_unip u.2, one_mul]
    have hm t : ‖m t j‖ ≤ 1 := norm_le_one_of_mem_maxK (k⁻¹).property _ _
    rw [he]
    refine (norm_sum_le ..).trans ?_
    have hb t : ‖r t * m t j‖ ≤ ‖r‖ := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hm t)).trans (norm_le_pi_norm r t)
    refine (Finset.sum_le_sum (fun t _ => hb t)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    gcongr <;> simp [r]

end

/-- The first half of the integrand has decay even after paying the cost. -/
def Paid (t c : ℝ) (F : MGL n K → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : unip n K) (a : Fin n → Kˣ) (k : maxK n K),
    F (D u a k) * (detNorm (D u a k)^t * diagWeight a ^ t) ≤
      C * Real.sqrt (borelDelta a) * diagWeight a ^ c

variable {t b c : ℝ}

lemma schwartz [IsArch K] (φ : 𝓢(Fin n → K, ℂ)) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (1+‖x‖)^N * ‖φ x‖ ≤ C := by
  obtain ⟨C,h⟩ : ∃ C, ∀ x, (1+‖x‖)^N * ‖φ x‖ ≤ C := by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m := (N,0)) (le_refl N) (le_refl 0) φ
    simp only [norm_iteratedFDeriv_zero] at h
    exact ⟨_, h⟩
  exact ⟨|C|, abs_nonneg _, fun x => (h x).trans (le_abs_self _)⟩

lemma paid_eq [IsArch K] (ht : 0 ≤ t) {W : MGL n K → ℂ} (hW : Decay b W)
    (hc : b < c) (φ : 𝓢(Fin n → K, ℂ)) :
    Paid t c (fun g => ‖W g‖ * ‖φ (lastRow g)‖) := by
  obtain ⟨N,hN⟩ := exists_nat_gt t
  let M := 2*n*N
  let d := absDegree K
  let r : ℝ := n + 1
  have hr : 1 ≤ r := by simp [r]
  obtain ⟨A,hA,ha⟩ := hW c hc (n*M)
  obtain ⟨B,hB,hb⟩ := schwartz φ (d*M)
  refine ⟨A * B * r^(d*M), by positivity, fun u a k => ?_⟩
  let g := D u a k
  let x := lastRow g
  let R := ratios a ^ n * (r * (1+‖x‖)) ^ d
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_ratios _))
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hr (by simp)))
  have hp := cost u a k hR (row u a k) ht hN.le
  change ‖W g‖ * ‖φ x‖ * _ ≤ _
  have := diagWeight_pos a
  calc
    _ ≤ ‖W g‖ * ‖φ x‖ * R^M := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (‖W g‖ * ratios a ^ (n*M)) * ((1+‖x‖)^(d*M) * ‖φ x‖) * r^(d*M) := by
      dsimp [R]; simp only [pow_mul, mul_pow]; ring
    _ ≤ (A * Real.sqrt (borelDelta a) * diagWeight a ^ c) * B * r^(d*M) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (ha u a k) (hb x)
        (by positivity) (by positivity)) (by positivity)
    _ = _ := by ring

omit [LocalFld K] in
lemma embed_diag (a : Fin n → Kˣ) :
    embedUL (Nat.le_succ n) (diag a) = diag (Fin.snoc a 1) := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · simp [embedUL_apply]
  · simp [embedUL_apply, Ne.symm (Fin.castSucc_ne_last _)]
  · simp [embedUL_apply]
  · simp [embedUL_apply_castSucc, Matrix.diagonal_apply]

lemma paid_adj (ht : 0 ≤ t) {W : MGL (n+1) K → ℂ}
    (hW : Decay b W) (hc : b < c) :
    Paid t c (fun g => ‖W (embedUL (Nat.le_succ n) g)‖ / Real.sqrt (detNorm g)) := by
  obtain ⟨N,hN⟩ := exists_nat_gt t
  obtain ⟨A,hA,ha⟩ := hW c hc ((n+1)*(2*n*N))
  refine ⟨A, hA, fun u a k => ?_⟩
  let e := embedUL (Nat.le_succ n) (R := K)
  let a' : Fin (n+1) → Kˣ := Fin.snoc a 1
  let u' : unip (n+1) K := ⟨e u.val,(embedUL_mem_unip ..).mpr u.2⟩
  let k' : maxK (n+1) K := ⟨e k.val,(embedUL_mem_maxK ..).mpr k.2⟩
  have he : e (D u a k) = D u' a' k' := by
    unfold D e
    rw [map_mul, map_mul, embed_diag]
  have hd : borelDelta a' = borelDelta a * detNorm (D u a k) := by
    simp [a', borelDelta_snoc, detNorm_D]
  have hw : diagWeight a' = diagWeight a := by simp [a', diagWeight_snoc]
  have hr i : uvol (a i) ≤ ratios a' ^ (n+1) := by
    simpa [a'] using le_ratios_pow a' (Fin.le_last i.castSucc)
  have hp := cost u a k (one_le_pow₀ (one_le_ratios a')) hr ht hN.le
  rw [← pow_mul] at hp
  dsimp only
  rw [div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.mpr (detNorm_pos _)), he]
  refine (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans ((ha u' a' k').trans_eq ?_)
  rw [hd, hw, Real.sqrt_mul (borelDelta_pos _).le]
  ring

lemma Paid.pair {F : MGL n K → ℝ} (h : Paid t c F)
    {W : MGL n K → ℂ} (hW : Decay b W) {d : ℝ} (hd : b < d)
    {z : MGL n K → ℂ}
    (he : ∀ g, ‖z g‖ = F g * ‖W g‖ * detNorm g ^ t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g, ‖z g‖ ≤ C * iwasawaWeight (t-c-d) g := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := hW d hd 0
  refine ⟨A * B, by positivity, fun g => ?_⟩
  obtain ⟨u,a,k,hg⟩ := iwasawa g
  have := diagWeight_pos a
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos this t)
  have hw := hb u a k
  rw [pow_zero, mul_one] at hw
  rw [he, hg, iwasawaWeight_apply]
  calc
    _ = F (D u a k) * (detNorm (D u a k)^t * diagWeight a ^ t) * ‖W (D u a k)‖ := by
      unfold D; ring
    _ ≤ _ := mul_le_mul (ha u a k) hw (norm_nonneg _) (by positivity)
    _ = _ := by
      conv_rhs => rw [← Real.sq_sqrt (borelDelta_pos a).le]
      rw [mul_assoc (A*B), mul_assoc (Real.sqrt (borelDelta a) ^ 2),
        ← Real.rpow_add this, show -(t-c-d)+t = c+d by ring, Real.rpow_add this]
      ring

variable [IsArch K] {b' : ℝ}

/-- Pointwise majorant in Iwasawa coordinates. -/
public theorem bound (r : Balanced)
    {W : MGL (r.rank n) K → ℂ} {W' : MGL n K → ℂ}
    (hW : Decay b W) (hW' : Decay b' W') (φ : 𝓢(Fin n → K, ℂ)) {s : ℂ}
    (ht : 0 ≤ s.re) (hs : b + b' < s.re) :
    ∃ (ε C : ℝ), 0 < ε ∧ 0 ≤ C ∧
      ∀ g, ‖bFn r W W' φ s g‖ ≤ C * iwasawaWeight ε g := by
  obtain ⟨c,hc,hc'⟩ := exists_between (show b < s.re-b' by linarith)
  obtain ⟨d,hd,hd'⟩ := exists_between (show b' < s.re-c by linarith)
  refine ⟨s.re-c-d, ?_⟩
  rw [exists_and_left]
  refine ⟨by linarith, ?_⟩
  cases r with
  | equal =>
    refine (paid_eq ht hW hc φ).pair hW' hd fun g => ?_
    rw [bFn, ieqFn, norm_mul, norm_mul, norm_mul, norm_nu]
    exact congrArg (· * detNorm g ^ s.re) (mul_right_comm _ _ _)
  | adj =>
    refine (paid_adj ht hW hc).pair hW' hd fun g => ?_
    rw [bFn, iadjFn, norm_mul, norm_mul, norm_nu, Complex.sub_re,
      show ((1:ℂ)/2).re = 1/2 by norm_num, Real.rpow_sub (detNorm_pos _),
      ← Real.sqrt_eq_rpow]
    ring

end OAI.NumberTheory.Langlands.Arch.RSBound

namespace OAI.NumberTheory.Langlands.Arch

open _root_.MeasureTheory MGL

public theorem decayIntegral_of_weight [IwasawaWeightIntegrable] : DecayIntegral where
  integrable r _ _ _ _ hb hb' hW hW' φ _ hs hm := by
    obtain ⟨ε,C,hε,-,h⟩ := RSBound.bound r hW hW' φ ((add_nonneg hb hb').trans hs.le) hs
    exact ((integrable_iwasawaWeight hε).const_mul C).mono' hm.aestronglyMeasurable
      (.of_forall h)

end OAI.NumberTheory.Langlands.Arch
