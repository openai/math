module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Keys.Keys

/-!
# Stability of moment readings
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Keys

open Choir Center Abelian Trace Filter
open scoped ComplexConjugate Topology

/- For words of unbounded length use clipped estimates. For length
at most two the proof also works directly, as the difference can be
estimated in terms of pointwise errors and their squares. -/

variable {I : Type}

private lemma norm_clip (d : ℕ) (z : ℂ) : ‖clip d z‖ ≤ d := by
  rw [clip]
  split_ifs with h
  · exact h
  · have hpos : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) (not_le.mp h)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']

private lemma clip_sub {d : ℕ} {a : ℂ} (ha : ‖a‖ ≤ d) (z : ℂ) :
    ‖clip d z - a‖ ≤ 2 * ‖z - a‖ := by
  rw [two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ z _).trans (add_le_add_left ?_ _)
  rw [clip]
  split_ifs with h
  · simp
  · have hpos : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) (not_le.mp h)
    rw [norm_sub_rev, show z - ((d : ℝ) / ‖z‖) • z = (1 - (d : ℝ) / ‖z‖) • z by
      rw [sub_smul, one_smul], norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr ((div_lt_one hpos).mpr (not_le.mp h)).le),
      sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
    exact (sub_le_sub_left ha _).trans (norm_sub_norm_le _ _)

private def bit (i : I × Bool) (a : I → ℂ) : ℂ :=
  if i.2 then a i.1 else conj (a i.1)

private lemma norm_bit (i : I × Bool) (a : I → ℂ) : ‖bit i a‖ = ‖a i.1‖ := by
  rw [bit]; split <;> simp

private lemma norm_chord {D : ℝ} {a : I → ℂ} (h : ∀ i, ‖a i‖ ≤ D)
    (l : List (I × Bool)) : ‖chord l a‖ ≤ D^l.length := by
  induction l with
  | nil => simp [chord]
  | cons i l ih =>
    rw [List.length_cons, pow_succ']
    change ‖bit i a * chord l a‖ ≤ _
    rw [norm_mul, norm_bit]
    gcongr
    · exact (norm_nonneg _).trans (h i.1)
    · exact h _

private lemma chord_diff (D : ℝ) (hD : 0 ≤ D) (l : List (I × Bool)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a t : I → ℂ) (r : ℝ), 0 ≤ r →
      (∀ i, ‖a i‖ ≤ D) → (∀ i, ‖t i - a i‖ ≤ r) →
      ((∀ i, ‖t i‖ ≤ D) ∨ l.length ≤ 2) →
      ‖chord l t - chord l a‖ ≤ K * (r + r^2) := by
  induction l with
  | nil => exact ⟨0, le_rfl, by simp [chord]⟩
  | cons i l ih =>
    obtain ⟨K, hK, ih⟩ := ih
    refine ⟨D^l.length + 1 + D*K, by positivity, ?_⟩
    intro a t r hr ha ht ht'
    specialize ih a t r hr ha ht (ht'.imp_right (by simp; omega))
    have head : ‖bit i t - bit i a‖ ≤ r := by
      unfold bit
      split
      · exact ht _
      · rw [← map_sub, Complex.norm_conj]; exact ht _
    have tail : ‖chord l t‖ ≤ D^l.length + r := by
      rcases ht' with ht'|len
      · exact (norm_chord ht' l).trans (le_add_of_nonneg_right hr)
      refine (norm_chord (D := D+r) (fun j => ?_) l).trans ?_
      · linarith [ht j, ha j, norm_sub_norm_le (t j) (a j)]
      · rw [List.length_cons] at len
        have : l.length ≤ 1 := by omega
        interval_cases l.length <;> simp [hr]
    change ‖bit i t * chord l t - bit i a * chord l a‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (bit i a * chord l t) _).trans ?_
    rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_bit]
    refine (add_le_add (mul_le_mul head tail (norm_nonneg _) hr)
      (mul_le_mul (ha _) ih (norm_nonneg _) hD)).trans ?_
    linarith [show 0 ≤ D ^ l.length * r^2 by positivity]

variable [Fintype I]

private def losses (t a : I → Table) (p : Prime) : ℝ :=
  ∑ i, ‖t i p - a i p‖ ^ 2

private lemma losses_nonneg (t a : I → Table) (p : Prime) : 0 ≤ losses t a p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma le_losses (t a : I → Table) (p : Prime) (i : I) :
    ‖t i p - a i p‖ ≤ Real.sqrt (losses t a p) := by
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum (f := fun i => ‖t i p - a i p‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

private lemma sample_diff (l : List (I × Bool)) {b : G → ℂ} (hb : Weight b)
    (φ : Prime → G) (d : I → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a t u : I → Table) (p : Prime) (η : ℝ),
      (∀ i, ‖a i p‖ ≤ d i) →
      (u = (fun i p => clip (d i) (t i p)) ∨ (l.length ≤ 2 ∧ u = t)) →
      0 ≤ η → η ≤ 1 →
      η * ‖sample φ l b u p - sample φ l b a p‖ ≤
        C * (η^2 + 5 * losses t a p) := by
  obtain ⟨D, hD⟩ := (Set.finite_range d).bddAbove
  have hd (i) : (d i : ℝ) ≤ D := by exact_mod_cast (hD (Set.mem_range_self i))
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ g, ‖b g‖ ≤ M := by
    obtain ⟨S,_,_,π,-,-,c,-,rfl⟩ := hb
    obtain ⟨M,hM⟩ := (Set.finite_range (fun s => ‖c s‖)).bddAbove
    exact ⟨M, fun g => hM (Set.mem_range_self (π g))⟩
  have : 0 ≤ M := (norm_nonneg _).trans (hM 1)
  obtain ⟨K, hK, hk⟩ := chord_diff D (by positivity) l
  refine ⟨K * M, by positivity, ?_⟩
  intro a t u p η ha hu hη hη'
  let r := 2 * Real.sqrt (losses t a p)
  have hr : 0 ≤ r := by unfold r; positivity
  have hu' (i) : ‖u i p - a i p‖ ≤ r := by
    rcases hu with choose|⟨-,choose⟩ <;> rw [choose]
    · exact (clip_sub (ha i) _).trans
        (mul_le_mul_of_nonneg_left (le_losses t a p i) (by norm_num))
    · exact (le_losses t a p i).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num))
  specialize hk (fun i => a i p) (fun i => u i p) r hr
    (fun i => (ha i).trans (hd i)) hu' (hu.imp
      (fun hu i => by rw [hu]; exact (norm_clip ..).trans (hd i)) And.left)
  rw [sample, sample, ← sub_mul, norm_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hk (hM _) (norm_nonneg _) (by positivity)) hη).trans ?_
  rw [show η * (K * (r + r^2) * M) = K * M * (η * (r + r^2)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hrsq : r^2 = 4 * losses t a p := by
    dsimp [r]
    rw [mul_pow, Real.sq_sqrt (losses_nonneg ..)]; ring
  linarith only [hrsq, sq_nonneg (η-r/2), mul_le_mul_of_nonneg_right hη' (sq_nonneg r)]

private lemma eventually_primes {P : Prime → Prop} (h : ∀ᶠ p in cofinite, P p) :
    ∀ᶠ R in atTop, ∀ p ∈ primes R, P p := by
  have hs : Set.Finite {p | ¬ P p} := h
  have : ∀ᶠ R in atTop, ∀ p ∈ {p | ¬ P p}, p ∉ primes R := by
    refine hs.eventually_all.mpr fun p _ => ?_
    filter_upwards [Real.tendsto_log_atTop.eventually
      (eventually_gt_atTop (Real.log (q p) * 200 / 11))] with R hR
    rw [primes]
    split
    · rw [Set.Finite.mem_toFinset]
      intro h
      change |Real.log (q p) - 6*L R| ≤ L R/2 at h
      have := (abs_le.mp h).1
      unfold L at this
      linarith
    · simp
  filter_upwards [this] with R hr p hp
  exact of_not_not fun h => hr p h hp

private lemma weight_pos {R : ℝ} (hR : 1 ≤ R) (p : Prime) : 0 ≤ weight R p := by
  have h : 0 ≤ Real.log (q p) := by
    by_cases h : q p = 0
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h))
  have := Real.log_nonneg hR
  unfold weight L
  positivity

private lemma sum_losses {R η : ℝ} {t a : I → Table}
    (h : ∀ i, errSq R (t i) (a i) < η^2) :
    ∑ p ∈ primes R, weight R p * losses t a p ≤ Fintype.card I * η^2 := by
  simp only [losses, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum (fun i _ => (h i).le)).trans (by simp)

lemma reading (φ : Prime → G) (l : List (I × Bool)) (b : G → ℂ) (hb : Weight b)
    (a : I → Table) (d : I → ℕ) (hd : ∀ᶠ p in cofinite, ∀ i, ‖a i p‖ ≤ d i)
    (m : ℂ) (hm : Tendsto (fun R => read φ l b R a) atTop (𝓝 m))
    (htotal : Tendsto (fun R => ∑ p ∈ primes R, weight R p) atTop (𝓝 1)) (ε : ℝ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ R in atTop, ∀ t : I → Table, (∀ i, errSq R (t i) (a i) < η^2) →
      ‖read φ l b R (fun i p => clip (d i) (t i p)) - m‖ < ε ∧
      (l.length ≤ 2 → ‖read φ l b R t - m‖ < ε) := by
  obtain ⟨C,hC,hc⟩ := sample_diff l hb φ d
  obtain ⟨η,hη,hη',hηε⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ C * (2 + 5 * Fintype.card I) * η < ε/2 := by
    apply ((frequently_gt_nhds (0 : ℝ)).and_eventually _).exists
    exact (ge_mem_nhds (by norm_num)).and
      ((continuousAt_const.mul continuousAt_id).eventually (gt_mem_nhds (by simpa using half_pos he)))
  refine ⟨η,hη,?_⟩
  filter_upwards [eventually_primes hd, Metric.tendsto_nhds.mp hm _ (half_pos he),
    htotal.eventually (ge_mem_nhds (show (1:ℝ) < 2 by norm_num)), eventually_ge_atTop 1]
    with R hd' hm' ht' hR t ht
  suffices ∀ u, (u = (fun i p => clip (d i) (t i p)) ∨ l.length ≤ 2 ∧ u = t) →
      ‖read φ l b R u - m‖ < ε from
    ⟨this _ (.inl rfl), fun h => this _ (.inr ⟨h,rfl⟩)⟩
  intro u hu
  rw [← dist_eq_norm_sub]
  refine (dist_triangle _ (read φ l b R a) _).trans_lt ?_
  refine add_halves ε ▸ add_lt_add (lt_of_le_of_lt ?_ hηε) hm'
  apply le_of_mul_le_mul_left _ hη
  rw [dist_eq_norm_sub, read, read, ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hη.le).trans ?_
  calc
    _ ≤ C * ((∑ p ∈ primes R, weight R p) * η^2 +
        5 * ∑ p ∈ primes R, weight R p * losses t a p) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_pos hR p),
        mul_left_comm]
      refine (mul_le_mul_of_nonneg_left (hc _ _ _ _ _ (hd' p hp) hu hη.le hη')
        (weight_pos hR p)).trans_eq ?_
      ring
    _ ≤ C * (2 * η^2 + 5 * (Fintype.card I * η^2)) := by gcongr; exact sum_losses ht
    _ = _ := by ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Keys
