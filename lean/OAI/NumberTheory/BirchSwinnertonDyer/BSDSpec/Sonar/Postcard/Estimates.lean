module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Statements
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Lift.Lift
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Closure
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Lift.Fourier
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Lift.PrimeBound
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Rate
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Zeta.Sharp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LawAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Uniform class estimates from the rational character estimate
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard

open Abelian Trace BSD BSD.Common

namespace Lift

open Sums Module NumberField Filter Real
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K] [Places K]

lemma nonprime (L : Ext K) (C : Set Gal(L/K)) (n : ℕ) (hn : ¬n.Prime) :
    classSeq L C n = 0 := by
  have h : {v : FPlace K | v.q = n ∧ v.p.val = n ∧ geo (standard K) L v ∈ C} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro v ⟨-, rfl, -⟩
    exact hn v.p.prop
  rw [classSeq, h, Set.ncard_empty, Nat.cast_zero]

lemma coeffs (N : Type) [Field N] [NumberField N] [Places N] [IsGalois ℚ N]
    (L : Ext K) [Algebra L N]
    (C : Set Gal(L/K)) (hc : ∀ x ∈ C, ∀ y, IsConj x y → y ∈ C) :
    ∃ a : Irr Gal(N/ℚ) → ℂ,
      ∑ r, ‖a r‖ ≤ finrank ℚ K * (finrank ℚ N : ℝ) ∧
      (C.ncard : ℂ) / Nat.card Gal(L/K) = ∑ r, a r * (if r = 1 then 1 else 0) ∧
      ∀ n : ℕ, (∀ _ : n.Prime, ¬(n : ℤ) ∣ discr N ∧ ¬(n : ℤ) ∣ discr K) →
        classSeq L C n = ∑ r, a r * Zeta.sequence r n := by
  obtain ⟨d, h, m, e⟩ := exists_probe N L C hc
  refine ⟨fun r ↦ r.coeff d, ?_, ?_, fun n hn ↦ ?_⟩
  · simpa only [IsGalois.card_aut_eq_finrank] using sum_coeff d _ h
  · rw [← m, trivial_coeff]; simp
  · by_cases hp : n.Prime
    · simp only [Zeta.sequence, _root_.dite_eq_left hp]
      exact (e ⟨n,hp⟩ (hn hp).1 (hn hp).2).symm.trans (expand _ (isCentral_frobLaw N _ _) _)
    · simp [nonprime _ _ _ hp, Zeta.sequence, hp]

section
variable {ι : Type} (d : ι → ℕ → ℂ) (M a : ι → ℂ)

lemma rate_sum (h : ∀ i, Rate (d i) 0 0 (M i) 0) (s : Finset ι) :
    Rate (fun n ↦ ∑ i ∈ s, a i * d i n) 0 0 (∑ i ∈ s, a i * M i) 0 := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Rate.zero le_rfl le_rfl le_rfl
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((h i).smul _).add ih

lemma bound_sum [Fintype ι] (e : ℕ → ℂ)
    {X : ℝ} (hx : 0 < X) {f : ℝ → ℂ} (hs : HasCompactSupport f) (ξ : ℝ)
    (h : ∀ n ∈ points X (tsupport f), e n = ∑ i, a i * d i n)
    (B : ℝ) (hb : ∀ i, ‖F (d i) 0 (M i) X f ξ‖ ≤ B) :
    ‖F e 0 (∑ i, a i * M i) X f ξ‖ ≤ (∑ i, ‖a i‖) * B := by
  have hs' : Function.support (fun t ↦ f t * phase t ξ) ⊆ tsupport f :=
    fun _ ht ↦ subset_tsupport _ (left_ne_zero_of_mul ht)
  have eq : F e 0 (∑ i, a i * M i) X f ξ = ∑ i, a i * F (d i) 0 (M i) X f ξ := by
    simp only [F, Sums.L, test_sum _ hx hs hs', mul_sub, Finset.sum_sub_distrib]
    congr 1
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ)]
      apply Finset.sum_congr rfl
      intro n hn
      rw [h n ((Set.Finite.mem_toFinset _).mp hn), Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · simp [Finset.sum_mul, mul_assoc]
  rw [eq, Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _)

end

lemma rate (S) (L) (h : Clear (standard K) S L) (C : Set Gal(L/K))
    (hc : ∀ x ∈ C, ∀ y, IsConj x y → y ∈ C) :
    Rate (classSeq L C) 0 0 ((C.ncard : ℂ) / Nat.card Gal(L/K)) 0 := by
  obtain ⟨N, _, _, _, _, -⟩ := closure_clear ⟨h, le_rfl⟩
  let := Places.canonical N
  obtain ⟨a, -, m, e⟩ := coeffs N L C hc
  rw [m]
  refine (rate_sum Zeta.sequence _ a Zeta.sequence_rate Finset.univ).congr_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop (discr N).natAbs, eventually_gt_atTop (discr K).natAbs]
    with n hn hk
  exact (e n (fun hp ↦ ⟨fun h ↦ hn.not_ge (le_discr N ⟨n,hp⟩ h),
    fun h ↦ hk.not_ge (le_discr K ⟨n,hp⟩ h)⟩)).symm

end Lift

open Lift Sums Module NumberField Filter Real
open scoped Classical ContDiff

public theorem estimates (K : Type) [Field K] [NumberField K] [Places K] :
    ClassEstimates K where
  class_rate := rate
  class_uniform d f hf hs := by
    let D := (finrank ℚ K * d).factorial
    have hd : 0 < (D : ℝ) := by exact_mod_cast Nat.factorial_pos _
    let B := D * (1 + log 4)
    have hb : D ≤ B := le_mul_of_one_le_right hd.le
      (le_add_of_nonneg_right (log_nonneg (by norm_num)))
    have hb' : 0 < B := hd.trans_le hb
    obtain ⟨c, hc, hsharp⟩ := Zeta.sharp_uniform hf hs
    let A := finrank ℚ K * (D : ℝ)
    have ha : 0 < A := mul_pos (by exact_mod_cast finrank_pos) hd
    refine ⟨A * c * B, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (D : ℝ),
      tendsto_log_atTop.eventually (eventually_ge_atTop ((discr K).natAbs : ℝ)),
      eventually_lt _ hs] with X hx hxd hxk hcut S hS L hl C hC ξ
    obtain ⟨N, _, _, _, _, hn, hu⟩ := closure_clear hl
    let := Places.canonical N
    have hk (p : Nat.Primes) (h : (p : ℤ) ∣ discr K) : (p.val : ℝ) ≤ log X :=
      (Nat.cast_le.mpr (le_discr K p h)).trans hxk
    have hp (p : Nat.Primes) (h : (p : ℤ) ∣ discr N) : (p.val : ℝ) ≤ log X := by
      by_contra bad
      refine hu p (mt (hk p) bad) (fun v hv he ↦ bad ?_) h
      rw [← he]
      exact hS v hv
    obtain ⟨a, hsum, m, e⟩ := coeffs N L C hC
    have hx0 : 0 < X := by positivity
    have hfq : 0 ≤ log (4 + |ξ|) := log_nonneg (by linarith [abs_nonneg ξ])
    have hlog : 0 ≤ log X := log_nonneg (by linarith)
    rw [m, show A * c * B / √X * (log X + log (4 + |ξ|)) =
      A * (c / √X * (B * log X + B * log (4 + |ξ|))) by ring]
    have hn' : (finrank ℚ N : ℝ) ≤ D := Nat.cast_le.mpr hn
    have hsum' : ∑ r, ‖a r‖ ≤ A :=
      hsum.trans (mul_le_mul_of_nonneg_left hn' (by positivity))
    apply le_trans _ (mul_le_mul_of_nonneg_right hsum' (by positivity))
    refine bound_sum Zeta.sequence _ a _ hx0 hs ξ (fun n hn0 ↦ e n (fun hprime ↦ ?_)) _ (fun r ↦ ?_)
    · have hgt := hcut n hn0.1 hn0.2
      exact ⟨mt (hp ⟨n,hprime⟩) hgt.not_ge, mt (hk ⟨n,hprime⟩) hgt.not_ge⟩
    · refine (hsharp N r X hx ξ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact add_le_add (log_discr_bound N D hn X hxd hp)
        (mul_le_mul_of_nonneg_right (hn'.trans hb) hfq)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard
