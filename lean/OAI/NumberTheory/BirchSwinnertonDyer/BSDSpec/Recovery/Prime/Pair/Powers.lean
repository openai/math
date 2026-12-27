module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Prime.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.PrimeCorr
import Mathlib.NumberTheory.Chebyshev

/-!
# Prime estimate

Quantitative cost in the explicit formula of prime-power
overlaps (and primes to omit). The main sum J.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Prime.Pair

open BSD P1 Common Set Real

variable (b : Pair)

public abbrev window := Ioo (b.T - 2*b.a) b.T

/-- Primes in the window (log time), excluding primes dividing D. -/
@[expose] public def primes (D : ℕ) : Finset Nat.Primes :=
  (finite_log_prime_le b.T).toFinset.filter (fun p => log p ∈ b.window ∧ ¬ p.val ∣ D)

public lemma mem_primes {D : ℕ} {p : Nat.Primes} :
    p ∈ b.primes D ↔ log p ∈ b.window ∧ ¬ p.val ∣ D := by
  simp only [primes,Finset.mem_filter,Finite.mem_toFinset,_root_.Set.mem_ofPred]
  exact and_iff_right_of_imp (fun h => h.1.2.le)

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Places K]

@[expose] public def J (D : ℕ) (g : Gal(K/ℚ)) :=
  ∑ p ∈ b.primes D, log p * frobLaw K p 1 g

private lemma room {s : Finset PrimeIndex}
    (hs : ∀ j ∈ s, primeTime j ∈ b.window)
    (p : ℕ) (hp : p.Prime) (hall : ∀ j ∈ s, j.1.val = p) :
    (s.card : ℝ)*log p ≤ log p + (if p ≤ 81 then 4 else 0) := by
  have lp := log_prime_pos ⟨p,hp⟩
  change 0 < log p at lp
  by_cases h : s.card ≤ 1
  · have : (s.card : ℝ)*log p ≤ 1*log p :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h) lp.le
    split <;> linarith
  have he : s.Nonempty := Finset.card_pos.mp (by omega)
  let f (j : PrimeIndex) := j.2.val
  obtain ⟨x,hx,hX⟩ := Finset.exists_min_image s f he
  obtain ⟨y,hy,hY⟩ := Finset.exists_max_image s f he
  have c : s.card ≤ (Finset.Icc (f x) (f y)).card :=
    Finset.card_le_card_of_injOn f (fun j hj => Finset.mem_Icc.mpr ⟨hX j hj,hY j hj⟩)
      (fun i hi j hj hij => Prod.ext (Subtype.ext ((hall i hi).trans (hall j hj).symm)) (Subtype.ext hij))
  rw [Nat.card_Icc] at c
  have xy := hX y hy
  have c' : (s.card : ℝ) + f x ≤ f y + 1 := by
    exact_mod_cast (show s.card + f x ≤ f y + 1 by omega)
  have u := (hs x hx).1
  have v := (hs y hy).2
  rw [primeTime,hall x hx] at u
  rw [primeTime,hall y hy] at v
  have t : (s.card : ℝ)*log p ≤ log p + 4 := by
    unfold f at c'
    linarith [b.small,mul_le_mul_of_nonneg_right c' lp.le]
  have m : (2:ℝ) ≤ s.card := by exact_mod_cast Nat.not_le.mp h
  have q : (p:ℝ) ≤ 81 := calc
    _ ≤ exp 4 := (log_le_iff_le_exp (by exact_mod_cast hp.pos)).mp
      (by linarith [mul_le_mul_of_nonneg_right m lp.le])
    _ = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
    _ ≤ (3 : ℝ)^4 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
    _ = _ := by norm_num
  rwa [_root_.ite_eq_left (show p ≤ 81 by exact_mod_cast q)]

private lemma high {s : Finset PrimeIndex}
    (hs : ∀ j ∈ s, primeTime j ∈ b.window)
    (h : ∀ j ∈ s, j.2 ≠ 1) :
    ∑ j ∈ s, log j.1 ≤ 1.5 * b.W := by
  let S := (Finset.Ioc 0 ⌊b.W⌋₊).filter Nat.Prime
  have into : ∀ j ∈ s, j.1.val ∈ S := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨j.1.2.pos,Nat.le_floor ?_⟩,j.1.2⟩
    have m : (2:ℝ) ≤ j.2.val := by
      have h1 : j.2.val ≠ 1 := fun e => h j hj (Subtype.ext e)
      exact_mod_cast (show 2 ≤ j.2.val by have := j.2.pos; omega)
    refine (log_le_iff_le_exp (by exact_mod_cast j.1.2.pos)).mp ?_
    have t := (hs j hj).2
    unfold primeTime at t
    linarith [mul_le_mul_of_nonneg_right m (log_prime_pos j.1).le]
  rw [← Finset.sum_fiberwise_of_maps_to' into (fun p => log p)]
  calc
    _ ≤ ∑ p ∈ S, (log p + (if p ≤ 81 then 4 else 0)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      exact b.room (fun j hj => hs j (Finset.mem_filter.mp hj).1)
        p (Finset.mem_filter.mp hp).2 (fun j hj => (Finset.mem_filter.mp hj).2)
    _ ≤ 1.4 * b.W + 81*4 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul]
      apply add_le_add
      · refine (Chebyshev.theta_le_log4_mul_x b.W_pos.le).trans
          (mul_le_mul_of_nonneg_right ?_ b.W_pos.le)
        rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
        push_cast
        linarith [log_two_lt_d9]
      · have sub : {p ∈ S | p ≤ 81} ⊆ Finset.Ioc 0 81 := by
          intro p hp
          obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hp).2.pos,hp'⟩
        have c := Finset.card_le_card sub
        rw [Nat.card_Ioc,Nat.sub_zero] at c
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by norm_num)
    _ ≤ _ := by
      have : 4000 ≤ b.W := b.big
      linarith

private lemma excluded {D : ℕ} (hd : 0 < D) {s : Finset PrimeIndex}
    (hs : ∀ j ∈ s, j.1.val ∣ D)
    (h : ∀ j ∈ s, j.2 = 1) :
    ∑ j ∈ s, log j.1 ≤ log D := by
  let f (j : PrimeIndex) := j.1.val
  have into : s.image f ⊆ D.primeFactors := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
    exact Nat.mem_primeFactors.mpr ⟨j.1.2,hs j hj,hd.ne'⟩
  have inj : InjOn f (s : Set PrimeIndex) := fun i hi j hj hij =>
    Prod.ext (Subtype.ext hij) ((h i hi).trans (h j hj).symm)
  have dvd : (∏ j ∈ s, j.1.val) ∣ D := by
    rw [← Finset.prod_image (f := fun p => p) inj]
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ into) (Nat.prod_primeFactors_dvd D)
  have pos (j : PrimeIndex) : 0 < (j.1:ℝ) := by exact_mod_cast j.1.2.pos
  rw [← log_prod (fun j _ => (pos j).ne')]
  exact log_le_log (Finset.prod_pos (fun j _ => pos j))
    (by exact_mod_cast Nat.le_of_dvd hd dvd)

private def cost (g : Gal(K/ℚ)) (j : PrimeIndex) :=
  log j.1 * frobLaw K j.1 j.2 g

private lemma cost_le (g : Gal(K/ℚ)) (j : PrimeIndex) : cost g j ≤ log j.1 := by
  let := Fintype.ofFinite Gal(K/ℚ)
  exact mul_le_of_le_one_right (log_prime_pos _).le
    ((Finset.single_le_sum (fun i _ => Law.mass_nonneg _ i) (Finset.mem_univ g)).trans_eq (Law.mass_sum _))

private lemma main_cost (g : Gal(K/ℚ)) {D : ℕ} {s : Finset PrimeIndex}
    (hs : ∀ j ∈ s, primeTime j ∈ b.window)
    (h : ∀ j ∈ s, j.2 = 1) (hn : ∀ j ∈ s, ¬ j.1.val ∣ D) :
    ∑ j ∈ s, cost g j ≤ b.J D g := by
  have into : s.image Prod.fst ⊆ b.primes D := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
    exact (b.mem_primes).mpr ⟨by simpa [primeTime,h j hj] using hs j hj, hn j hj⟩
  have inj : InjOn Prod.fst (s : Set PrimeIndex) := fun i hi j hj hij =>
    Prod.ext hij ((h i hi).trans (h j hj).symm)
  unfold J
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg into
    (fun p _ _ => mul_nonneg (log_prime_pos _).le (Law.mass_nonneg _ _)))
  rw [Finset.sum_image inj]
  exact Finset.sum_le_sum (fun j hj => by simp [cost,h j hj]; exact le_rfl)

private lemma low_cost (g : Gal(K/ℚ)) {D : ℕ} (hd : 0 < D) {s : Finset PrimeIndex}
    (hs : ∀ j ∈ s, primeTime j ∈ b.window)
    (h : ∀ j ∈ s, j.2 = 1) :
    ∑ j ∈ s, cost g j ≤ b.J D g + log D := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun j => j.1.val ∣ D), add_comm]
  refine add_le_add (b.main_cost g ?_ ?_ ?_)
    ((Finset.sum_le_sum (fun j _ => cost_le g j)).trans (excluded hd ?_ ?_))
  all_goals simp only [Finset.mem_filter]; grind

private lemma total_cost (g : Gal(K/ℚ)) {D : ℕ} (hd : 0 < D) {s : Finset PrimeIndex}
    (hs : ∀ j ∈ s, primeTime j ∈ b.window) :
    ∑ j ∈ s, cost g j ≤ b.J D g + log D + 1.5 * b.W := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun j => j.2 = 1)]
  refine add_le_add (b.low_cost g hd ?_ ?_)
    ((Finset.sum_le_sum (fun j _ => cost_le g j)).trans (b.high ?_ ?_))
  all_goals simp only [Finset.mem_filter]; grind

private lemma weight (t : ℝ) :
    exp (-t/2) * b.hit t ≤ 3*b.a/b.W := by
  have m : b.hit t ≤ b.a * exp ((t+b.a-b.T)/2) := by
    by_cases h : 0 ≤ t+b.a-b.T
    · exact (b.hit_le t).trans (le_mul_of_one_le_right b.pos.le
        (one_le_exp_iff.mpr (by linarith)))
    rw [hit,patch_eq]
    refine max_le ?_ (mul_nonneg b.pos.le (exp_pos _).le)
    calc
      _ ≤ b.a - (b.T - b.a - t) :=
        sub_le_sub (min_le_left ..) (le_max_right ..)
      _ ≤ b.a * ((t+b.a-b.T)/2+1) := by
        nlinarith [b.small]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) b.pos.le
  rw [le_div_iff₀ b.W_pos]
  calc
    _ ≤ exp (-t/2) * (b.a * exp ((t+b.a-b.T)/2)) * b.W :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m (exp_pos _).le) b.W_pos.le
    _ = exp (b.a/2) * b.a := by
      rw [mul_left_comm _ b.a, mul_assoc,W,← exp_add,← exp_add,mul_comm]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((exp_le_exp.mpr (by linarith [b.small])).trans exp_one_lt_three.le) b.pos.le

private lemma miss {t : ℝ} (ht : t ∉ b.window) : b.hit t = 0 := by
  by_cases h : t ≤ b.T - 2*b.a
  · exact b.hit_out h
  have : b.T ≤ t := le_of_not_gt (fun he => ht ⟨lt_of_not_ge h,he⟩)
  rw [hit,patch_eq]
  exact max_eq_right (sub_nonpos.mpr (min_le_of_right_le
    (le_max_of_le_left (sub_nonpos.mpr this))))

private lemma one_pay (g : Gal(K/ℚ)) (j : PrimeIndex) :
    - (Nat.card Gal(K/ℚ) : ℝ) * pCorr K j (b.test g) (b.test g) ≤
      if primeTime j ∈ b.window then (3*b.a/b.W) * cost g j else 0 := by
  let L := frobLaw K j.1 j.2
  rw [pCorr, neg_mul, mul_left_comm, b.gauge _ _ (primeTime_pos j).le]
  calc
    _ ≤ -(primeWeight j * (0 - L g * b.hit (primeTime j))) := by
      refine neg_le_neg (mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) (primeWeight_pos _).le)
      exact mul_nonneg (mul_nonneg (by norm_num) (Law.mass_nonneg _ _)) (le_max_right ..)
    _ = (exp (-primeTime j / 2) * b.hit (primeTime j)) * cost g j := by
      unfold primeWeight L cost
      ring
    _ ≤ _ := by
      split
      · exact mul_le_mul_of_nonneg_right (b.weight _) (mul_nonneg (log_prime_pos _).le (Law.mass_nonneg _ _))
      · rw [b.miss (by assumption),mul_zero,zero_mul]

public lemma powers (g : Gal(K/ℚ)) {D : ℕ} (hd : 0 < D) :
    - (Nat.card Gal(K/ℚ) : ℝ) * pTerm K (b.test g) ≤
      (3*b.a/b.W) * (b.J D g + log D + 1.5 * b.W) := by
  refine le_of_tendsto' ((b.bv g).hasSum_pTerm.mul_left _) (fun s => ?_)
  apply le_trans (Finset.sum_le_sum (fun j _ => b.one_pay g j))
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (b.total_cost g hd (fun j hj => (Finset.mem_filter.mp hj).2))
    (div_nonneg (by have := b.pos; positivity) b.W_pos.le)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Prime.Pair
