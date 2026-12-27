module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Zeta.Formula
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Rate
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Varying
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Irr.Fourier
import Mathlib.NumberTheory.Chebyshev

/-!
# Zeta estimate

The sharp smooth estimate for any Artin character (here an irreducible).
The zeta case supplies the rate for rational primes.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Zeta

open BSD BSD.P1 BSD.Common Real Function MeasureTheory
open ArithmeticFunction hiding log
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Places K]
  (r : Irr Gal(K/ℚ))

@[expose] def sequence (n : ℕ) : ℂ :=
  if hn : n.Prime then (frobLaw K ⟨n,hn⟩ 1).expect r.char else 0

private def q (j : PrimeIndex) : ℕ := (j.1:ℕ)^(j.2:ℕ)

private lemma two_le_q (j : PrimeIndex) : 2 ≤ q j :=
  j.1.2.two_le.trans (Nat.le_self_pow j.2.2.ne' _)

private def depo : ℕ → ℂ :=
  extend q (fun j ↦ (frobLaw K j.1 j.2).expect r.char) 0

private lemma q_inj : Injective q := by
  rintro ⟨a,k⟩ ⟨b,j⟩ h
  change (a:ℕ)^(k:ℕ) = (b:ℕ)^(j:ℕ) at h
  have e : a = b := Subtype.ext (Nat.prime_eq_prime_of_dvd_pow (m := j)
    a.2 b.2 (by rw [← h]; exact dvd_pow_self _ k.2.ne'))
  subst b
  exact Prod.ext rfl (Subtype.ext (Nat.pow_right_injective a.2.two_le h))

private lemma depo_q (j : PrimeIndex) :
    depo r (q j) = (frobLaw K j.1 j.2).expect r.char :=
  q_inj.extend_apply _ _ _

private lemma depo_of_not {n : ℕ} (hn : n ∉ Set.range q) : depo r n = 0 :=
  extend_apply' _ _ _ hn

private lemma seq_prime {n : ℕ} (hn : n.Prime) : sequence r n = depo r n := by
  simpa [sequence, hn, q] using (depo_q r (⟨n,hn⟩, 1)).symm

private lemma depo_bound (n : ℕ) : ‖depo r n‖ ≤ r.d := by
  by_cases hn : n ∈ Set.range q
  · obtain ⟨j,rfl⟩ := hn
    rw [depo_q]
    let := Fintype.ofFinite Gal(K/ℚ)
    generalize frobLaw K j.1 j.2 = L
    rw [Law.expect_eq]
    calc
      _ ≤ ∑ g, L g * r.d := by
        refine (norm_sum_le ..).trans (Finset.sum_le_sum fun g _ ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (L.nonneg g)]
        exact mul_le_mul_of_nonneg_left (r.norm_char_le g) (L.nonneg g)
      _ = _ := by rw [← Finset.sum_mul, L.sum_eq_one, one_mul]
  · simp [depo_of_not r hn]

private lemma seq_bound (n : ℕ) : ‖sequence r n‖ ≤ r.d := by
  by_cases hn : n.Prime
  · rw [seq_prime r hn]; exact depo_bound r n
  · simp [sequence, hn]

lemma growth : Growth (sequence r) 0 :=
  ⟨r.d, by exact_mod_cast r.d_pos, fun n _ ↦ by simpa using seq_bound r n⟩

variable {D : ℝ}

private def part (p : Probe D) (n : ℕ) : ℝ :=
  (p.c * (↑(Λ n / n) * depo r n * p.modulated (logAt p.X n))).re

private lemma part_q (p : Probe D) (j : PrimeIndex) : part r p (q j) = ticket r p j := by
  have hq : 0 < (q j : ℝ) := by have := two_le_q j; positivity
  have hl : log (q j) = primeTime j := by rw [q, Nat.cast_pow, log_pow]; rfl
  have hm : Λ (q j) = log j.1 :=
    (vonMangoldt_apply_pow j.2.2.ne').trans (vonMangoldt_apply_prime j.1.2)
  rw [part, depo_q, hm, logAt, log_div hq.ne' p.X_pos.ne', ticket, ← hl, exp_neg,
    exp_log hq, div_eq_mul_inv]

private def slots (p : Probe D) : Finset ℕ :=
  (finite_points p.X_pos (show IsCompact (Set.Icc (-D) D) from isCompact_Icc)).toFinset

private lemma support_mod (p : Probe D) :
    support p.modulated ⊆ Set.Icc (-D) D :=
  fun _ ht ↦ p.supp (left_ne_zero_of_mul ht)

private lemma ticket_sum (p : Probe D) :
    ∑' j, ticket r p j = ∑ n ∈ slots p, part r p n := by
  have hs : support (part r p) ⊆ Set.range q := by
    intro n hn
    by_contra h
    exact hn (by simp [part, depo_of_not r h])
  simp_rw [← part_q]
  rw [q_inj.tsum_eq hs]
  refine tsum_eq_sum fun n hn ↦ ?_
  by_contra h
  have hm : p.modulated (logAt p.X n) ≠ 0 := fun he ↦ h (by simp [part, he])
  obtain ⟨j,rfl⟩ := hs h
  exact hn ((Set.Finite.mem_toFinset _).mpr ⟨two_le_q j, support_mod p hm⟩)

private lemma error_identity (p : Probe D) :
    (∑' j, ticket r p j) - (p.c * test (sequence r) p.X p.modulated).re =
      ∑ n ∈ slots p with ¬n.Prime, part r p n := by
  rw [ticket_sum, slots, test_sum _ p.X_pos isCompact_Icc (support_mod p),
    Finset.mul_sum, Complex.re_sum, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : n.Prime
  · simp [hn, part, vonMangoldt_apply_prime hn, weight, seq_prime r hn]
  · simp [hn, sequence]

private lemma mem_slots {p : Probe D} {n : ℕ} (hn : n ∈ slots p) :
    n ∈ points p.X (Set.Icc (-D) D) :=
  (Set.Finite.mem_toFinset _).mp hn

private lemma cheb (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Probe D,
      ∑ n ∈ slots p with ¬n.Prime, Λ n ≤ C * √p.X := by
  obtain ⟨D', hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  obtain ⟨b,hb,h⟩ := points_size (show IsCompact (Set.Icc (-D) D) from isCompact_Icc)
  refine ⟨(|D'|+1) * √b, by positivity, ?_⟩
  intro p
  calc
    _ ≤ Chebyshev.psi (b*p.X) - Chebyshev.theta (b*p.X) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ (fun n hn ↦ ?_))
        (fun _ _ _ ↦ vonMangoldt_nonneg)
      have hm := mem_slots hn
      exact Finset.mem_Ioc.mpr
        ⟨lt_of_lt_of_le (by decide) hm.1, Nat.le_floor (h p.X p.X_pos n hm)⟩
    _ ≤ _ := (hD _).trans (by
      rw [sqrt_mul (by positivity), mul_assoc]
      gcongr
      exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

private lemma powers (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K]
      [IsGalois ℚ K] [Places K] (r : Irr Gal(K/ℚ)) (p : Probe D),
      |(∑' j, ticket r p j) - (p.c * test (sequence r) p.X p.modulated).re| ≤
        C * p.bill K := by
  obtain ⟨A, hA, ha⟩ := cheb D
  refine ⟨A * exp D * 2, by positivity, fun K _ _ _ _ r p ↦ ?_⟩
  let B := exp D * (2 * p.scale)
  have := p.scale0
  have hB : 0 ≤ B := by unfold B; positivity
  have hd : 0 < (r.d : ℝ) := by exact_mod_cast r.d_pos
  have hx := p.X_pos
  rw [error_identity]
  calc
    _ ≤ (∑ n ∈ slots p with ¬n.Prime, Λ n) * (r.d * B / p.X) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun n hn ↦ ?_)
      obtain ⟨hn2,hl,_⟩ := mem_slots (Finset.mem_filter.mp hn).1
      have hnL : 0 ≤ Λ n := vonMangoldt_nonneg
      apply (Complex.abs_re_le_norm _).trans
      rw [norm_mul, norm_mul, norm_mul, p.unit, one_mul, p.norm_modulated,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hb : exp (-logAt p.X n) * ‖p.f (logAt p.X n)‖ ≤ B :=
        mul_le_mul (exp_le_exp.mpr (by linarith)) (p.sup _) (by positivity) (by positivity)
      rw [exp_neg, logAt_exp hx hn2, inv_div] at hb
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul (depo_bound r n) hb
          (by positivity) hd.le) hx.le) hnL)
      exact le_of_eq (by field_simp)
    _ ≤ A * √p.X * (r.d * B / p.X) := by gcongr; exact ha p
    _ ≤ A * √p.X * (p.H K * B / p.X) := by gcongr; exact p.d_le r
    _ = _ := by
      unfold B Probe.bill
      have he : √p.X ^ 2 = p.X := sq_sqrt hx.le
      field_simp
      rw [he]
      ring

private lemma F_probe (p : Probe D) (M : ℂ) :
    F (sequence r) 0 M p.X p.f p.ξ =
      test (sequence r) p.X p.modulated - M * hat p.f p.ξ := by
  unfold Probe.modulated
  simp [F, L, hat]

private lemma coarse (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K]
      [IsGalois ℚ K] [Places K] (r : Irr Gal(K/ℚ))
      (M : ℂ), ‖M‖ ≤ 1 → ∀ p : Probe D, ¬p.Right →
      ‖F (sequence r) 0 M p.X p.f p.ξ‖ ≤ C * p.bill K := by
  have hs : IsCompact (Set.Icc (-D) D) := isCompact_Icc
  obtain ⟨A,hA,h⟩ := mass_log 0 1 hs
  refine ⟨(A * (D+1) * 2 + √(2*D)) * √(exp (D+1)), by positivity,
    fun K _ _ _ _ r M hM p hp ↦ ?_⟩
  have hp : log p.X ≤ D+1 := le_of_not_ge hp
  have hx := p.X_pos
  have := p.scale0
  have := p.H1 K
  have hm : mass (sequence r) p.X (Set.Icc (-D) D) ≤ A * (D+1) * p.H K := by
    specialize h p.X p.large (fun _ ↦ 1) (fun _ _ ↦ by simp)
    rw [rpow_zero, mul_one] at h
    calc
      _ ≤ mass (fun _ ↦ 1) p.X (Set.Icc (-D) D) * p.H K := by
        rw [mass_eq _ hx hs, mass_eq _ hx hs, Finset.sum_mul]
        refine Finset.sum_le_sum fun n hn ↦ ?_
        rw [norm_one, mul_one]
        exact mul_le_mul_of_nonneg_left ((seq_bound r n).trans (p.d_le r))
          (weight_nonneg (mem_slots (p := p) hn).1)
      _ ≤ _ := by gcongr; exact h.trans (by gcongr)
  rw [F_probe]
  calc
    _ ≤ (A * (D+1) * p.H K) * (2 * p.scale) + p.H K * (√(2*D) * p.scale) := by
      apply (norm_sub_le ..).trans
      rw [norm_mul]
      apply add_le_add
      · apply le_trans _ (mul_le_mul_of_nonneg_right hm (by positivity))
        exact test_mass _ hx hs (support_mod p) (fun t _ ↦ by rw [p.norm_modulated]; exact p.sup t)
      · gcongr
        · exact hM.trans (p.H1 K)
        · exact (hat_le ..).trans (p.l1.trans (by gcongr; exact p.le_scale))
    _ = (A * (D+1) * 2 + √(2*D)) * √p.X * p.bill K := by unfold Probe.bill; field_simp
    _ ≤ _ := by have := p.bill0 K; gcongr; exact (log_le_iff_le_exp hx).mp hp

private lemma estimate (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K]
      [IsGalois ℚ K] [Places K] (r : Irr Gal(K/ℚ)) (p : Probe D),
      (p.c * F (sequence r) 0 (if r = 1 then 1 else 0) p.X p.f p.ξ).re ≤ C * p.bill K := by
  obtain ⟨B,hB,hb⟩ := coarse hD
  obtain ⟨E,hE,he⟩ := powers D
  obtain ⟨A,hA,ht⟩ := ticket_estimate hD
  refine ⟨max B (A + E), by positivity, fun K _ _ _ _ r p ↦ ?_⟩
  by_cases hp : p.Right
  · rw [F_probe, mul_sub, Complex.sub_re]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (p.bill0 K))
    rw [add_mul]
    have h₁ := le_of_abs_le (ht K r p hp)
    have h₂ := neg_le_of_abs_le (he K r p)
    linarith only [h₁, h₂]
  · apply (Complex.re_le_norm _).trans
    rw [norm_mul, p.unit, one_mul]
    exact (hb K r _ (by split <;> simp) p hp).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (p.bill0 K))

private lemma angle (z : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ (c * z).re = ‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1, norm_one, by simp [hz]⟩
  refine ⟨↑‖z‖ / z, ?_, by rw [div_mul_cancel₀ _ hz, Complex.ofReal_re]⟩
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_self (norm_ne_zero_iff.mpr hz)]

/-- Varying-window bound, uniform in field, character, dilation and modulation.
`height K T ξ` is log |disc| + degree × log (3 + T + |ξ|). -/
theorem varying {S : Set ℝ} (hs : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K]
      [IsGalois ℚ K] [Places K] (r : Irr Gal(K/ℚ))
      (X : ℝ), 2 ≤ X → ∀ T : ℝ, 1 ≤ T → ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f →
      support f ⊆ S → ∀ R : ℝ, l2 f ≤ R → l2 (deriv f) ≤ T*R → ∀ ξ : ℝ,
      ‖F (sequence r) 0 (if r = 1 then 1 else 0) X f ξ‖ ≤
        C * height K T ξ / √X * √T * R := by
  obtain ⟨b,hb⟩ := hs.exists_bound_of_continuousOn continuous_id.continuousOn
  have hS : S ⊆ Set.Icc (-max 1 b) (max 1 b) := fun x hx ↦
    abs_le.mp ((hb x hx).trans (le_max_right ..))
  obtain ⟨C,hC,h⟩ := estimate (le_max_left 1 b)
  refine ⟨C,hC,fun K _ _ _ _ r X hX T hT f hf hs R hlo hhi ξ ↦ ?_⟩
  obtain ⟨c,hc,he⟩ := angle (F (sequence r) 0 (if r = 1 then 1 else 0) X f ξ)
  rw [← he]
  refine (h K r ⟨f,hf,le_max_left ..,hs.trans hS,T,R,hT,hlo,hhi,X,hX,ξ,c,hc⟩).trans_eq ?_
  simp only [Probe.bill, Probe.H, Probe.scale]
  ring

variable {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)

include hf hs

/-- Uniform in field, character, dilation and modulation. -/
theorem sharp_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K]
      [IsGalois ℚ K] [Places K] (r : Irr Gal(K/ℚ))
      (X : ℝ), 2 ≤ X → ∀ ξ : ℝ,
      ‖F (sequence r) 0 (if r = 1 then 1 else 0) X f ξ‖ ≤
        C / √X * (log |(NumberField.discr K : ℝ)| + Module.finrank ℚ K * log (4+|ξ|)) := by
  let R := max 1 (max (l2 f) (l2 (deriv f)))
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_left ..)
  obtain ⟨C,hC,h⟩ := varying hs
  refine ⟨C*R, by positivity, fun K _ _ _ _ r X hX ξ ↦ ?_⟩
  refine (h K r X hX 1 le_rfl f hf (subset_tsupport _) R
    (le_max_of_le_right (le_max_left ..))
    (by rw [one_mul]; exact le_max_of_le_right (le_max_right ..)) ξ).trans_eq ?_
  rw [sqrt_one, height, show (3:ℝ)+1 = 4 by norm_num]
  ring

theorem sharp :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ ξ : ℝ,
      ‖F (sequence r) 0 (if r = 1 then 1 else 0) X f ξ‖ ≤
        C / √X * log (4+|ξ|) := by
  obtain ⟨C,hC,h⟩ := sharp_uniform hf hs
  have hd := log_discr_nn K
  have hr := Module.finrank_pos (R := ℚ) (M := K)
  refine ⟨C * (log |(NumberField.discr K : ℝ)| + Module.finrank ℚ K),
    by positivity, fun X hX ξ ↦ (h K r X hX ξ).trans ?_⟩
  rw [← div_mul_eq_mul_div, mul_assoc, add_mul]
  gcongr
  exact le_mul_of_one_le_right hd (by
    rw [show (4:ℝ) = 3+1 by norm_num]; exact one_le_lg le_rfl ξ)

omit hf hs

-- In particular, feed varying tests themselves to the cutoff converse.
private lemma fixed : FixedTests (sequence r) 0 0 (if r = 1 then 1 else 0) 0 := by
  intro S hs ε hε a ha
  obtain ⟨C,hC,h⟩ := varying hs
  let A := log |(NumberField.discr K : ℝ)| + Module.finrank ℚ K * (3^ε / ε)
  have hd := log_discr_nn K
  have hr := Module.finrank_pos (R := ℚ) (M := K)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨1,C*A, by positivity, fun X hX f hf hs R hR hn ↦ ?_⟩
  have hx : 1 ≤ X := by linarith
  specialize h K r X hX (X^a) (one_le_rpow hx ha.1) f hf hs R
    (by simpa using hn 0 (by decide)) (by simpa using hn 1 le_rfl) 0
  simp only [F, phase, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
  have ht : height K (X^a) 0 ≤ A * X^ε := by
    unfold A height
    rw [add_mul, mul_assoc, abs_zero, add_zero]
    gcongr
    · exact le_mul_of_one_le_right hd (one_le_rpow hx hε.le)
    · have ht : X^a ≤ X := (rpow_le_rpow_of_exponent_le hx ha.2).trans_eq (rpow_one _)
      apply (log_le_log (by positivity) (by linarith : 3+X^a ≤ 3*X)).trans
      rw [div_mul_eq_mul_div, ← mul_rpow (by positivity) (by positivity)]
      exact log_le_rpow_div (by positivity) hε
  apply h.trans
  calc
    _ ≤ C * (A * X^ε) / √X * √(X^a) * R := by gcongr
    _ = _ := by
      rw [rpow_add (by positivity : 0 < X), zero_sub, rpow_neg (by positivity : 0 ≤ X),
        B, zero_add, ← sqrt_eq_rpow, ← sqrt_eq_rpow]
      ring

theorem sequence_rate : Rate (sequence r) 0 0 (if r = 1 then 1 else 0) 0 := by
  refine ⟨le_rfl, le_rfl, le_rfl, growth r, ?_⟩
  rw [show maxBeta 0 = 0 by simp [maxBeta]]
  exact (fixed r).band le_rfl le_rfl (growth r)

include K in
private lemma primes_aux : Rate (fun n ↦ if n.Prime then 1 else 0) 0 0 1 0 := by
  have h := sequence_rate (K := K) 1
  rw [_root_.ite_eq_left rfl] at h
  refine h.congr (fun n _ ↦ ?_)
  unfold sequence
  split
  · rw [show (1 : Irr Gal(K/ℚ)).char = fun _ ↦ 1 by ext; simp, Law.expect_const]
  · rfl

theorem primes_rate : Rate (fun n ↦ if n.Prime then 1 else 0) 0 0 1 0 := by
  have : IsGalois ℚ ℚ := ⟨⟩
  exact @primes_aux ℚ _ _ this _

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Zeta
