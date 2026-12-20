module

public import OAI.NumberTheory.BSD.C16.Analytic.Spectral
public import OAI.NumberTheory.BSD.AnalyticInput
public import OAI.NumberTheory.RankCircuits.Analytic.HW.Table

/-!
Prime side of the ramp explicit formula: Laplace moments, then
truncation to first two powers on any cofinite set of primes.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C16.Analytic

open RankCircuits.DirSeries
open RankCircuits.HW (Table)
open Filter Real

variable (T : Table)

theorem ampl_hasSum (s : ℝ)
    (h : Abs (diff T.coeff) ((s:ℂ)+1/2).re) :
    HasSum (fun q : PP => T.ampl q * exp (-s*q.y)) (T.tone s).re := by
  refine (Complex.reCLM.hasSum h.hasSum).congr_fun (fun q => ?_)
  rw [← T.ampl_term, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  rfl

def ramp (x : ℝ) := ∑' q : PP, T.ampl q * max (x-q.y) 0

theorem ramp_hasSum (x : ℝ) :
    HasSum (fun q : PP => T.ampl q * max (x-q.y) 0) (ramp T x) := by
  unfold ramp
  apply Summable.hasSum
  apply (hasSum_sum_of_ne_finset_zero (s := through x) _).summable
  simp only [mem_through, not_le]
  intro q h
  rw [max_eq_right (by cash), mul_zero]

theorem ramp_lap (n : ℕ) (hn : 2 ≤ n) :
    Lap n (ramp T) (T.tone (n+1)).re := by
  rw [← show (((n:ℝ)+1:ℝ):ℂ) = n+1 by push_cast; rfl,
    ← (ampl_hasSum T _ (T.tone_abs (by simp; cash))).tsum_eq]
  apply Lap.tsum (fun q => (Lap.ramp hn q.y_pos.le).smul _)
    (ampl_hasSum T 1 (T.tone_abs (by norm_num))).summable.abs
  rintro q u ⟨hu,hu'⟩
  rw [mul_left_comm, abs_mul, abs_mul (T.ampl q) (exp _),
    abs_of_nonneg (show 0 ≤ u^n * max (-log u-q.y) 0 by positivity),
    abs_of_pos (exp_pos _), neg_mul, one_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rcases hu.eq_or_lt with hu|hu
  · rw [← hu, zero_pow (by omega), zero_mul]; positivity
  calc
    _ ≤ u * exp (-log u-q.y) := by
      apply mul_le_mul (pow_le_of_le_one hu.le hu' (by omega)) _
        (le_max_right _ _) hu.le
      cash [add_one_le_exp (-log u-q.y), exp_pos (-log u-q.y)]
    _ = _ := by
      nth_rw 1 [← exp_log hu]
      rw [← exp_add]
      ring_nf

theorem ramp_small (h : Abs T.coeff (2/5)) :
    ∃ c C : ℝ, ∀ x, 0 ≤ x → |ramp T x - c*x| ≤ C := by
  have h₀ : HasSum T.ampl (T.tone 0).re := by
    simpa using ampl_hasSum T 0 (h.diff (by norm_num))
  have h₁ := (ampl_hasSum T (-(1/20)) (h.diff (by norm_num))).summable.abs.mul_left 20
  refine ⟨(T.tone 0).re, ∑' q, 20 * |T.ampl q * exp (- -(1/20)*q.y)|, ?_⟩
  intro x hx
  rw [← ((ramp_hasSum T x).sub (h₀.mul_right x)).tsum_eq, ← Real.norm_eq_abs]
  apply tsum_of_norm_bounded h₁.hasSum
  intro q
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _),
    mul_left_comm (20:ℝ), neg_neg]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  cash [q.y_pos, add_one_le_exp (1/20*q.y)]

variable (S : Set Nat.Primes)

theorem ramp_split (x : ℝ) :
    ramp (T.lo S) x + ramp (T.hi S) x = ramp T x := by
  refine ((ramp_hasSum _ x).add (ramp_hasSum _ x)).unique
    ((ramp_hasSum _ x).congr_fun (fun q => ?_))
  simp only [Table.ampl, ← add_mul, T.split S]

theorem ramp_lo (b : Nat.Primes → ℕ → ℝ) (hb : ∀ q : PP, q.p ∈ S → T.a q = b q.p q.k)
    (x : ℝ) (s : Finset Nat.Primes)
    (hs : ∀ p, logp p ≤ x → (p ∈ s ↔ p ∈ S)) :
    ramp (T.lo S) x = rampSum s b x := by
  let r : Finset ℕ+ := {1,2}
  have hr (q : PP) : q.2 ∈ r ↔ q.k ≤ 2 := by
    simp only [r, Finset.mem_insert, Finset.mem_singleton, PNat.coe_inj.symm]
    change (q.k = 1 ∨ q.k = 2) ↔ _
    have := q.k_pos
    omega
  have agrees (q : PP) (hy : q.y ≤ x) : q.p ∈ s ↔ q.p ∈ S :=
    hs q.p ((logp_le_ppTime _ q.k_pos).trans hy)
  unfold ramp rampSum
  rw [tsum_eq_sum (s := s ×ˢ r) ?_, Finset.sum_product]
  · apply Finset.sum_congr rfl
    intro p hp
    have inj : Function.Injective (fun n : ℕ+ => (n:ℕ)) := fun _ _ => PNat.eq
    rw [show ({1,2} : Finset ℕ) = r.image (fun n : ℕ+ => (n:ℕ)) by simp [r],
      Finset.sum_image inj.injOn]
    apply Finset.sum_congr rfl
    intro j hj
    let q : PP := (p,j)
    change (T.lo S).ampl q * max (x-q.y) 0 =
      ppWeight q.p q.k * b q.p q.k * max (x-q.y) 0
    rcases le_total x q.y with h|h
    · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, mul_zero]
    have hp' := (agrees q h).mp hp
    have ea : (T.lo S).a q = T.a q :=
      Set.indicator_of_mem (show q ∈ {q : PP | q.p ∈ S ∧ q.k ≤ 2} from
        ⟨hp', (hr q).mp hj⟩) T.a
    rw [Table.ampl, ea, hb q hp', ppWeight]
    change b q.p q.k * logp q.p * exp (-q.y/2) * _ =
      logp q.p * exp (-q.y/2) * b q.p q.k * _
    ring
  · intro q hq
    change PP at q
    rcases le_total x q.y with h|h
    · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
    have ea : (T.lo S).a q = 0 :=
      Set.indicator_of_notMem (show q ∉ {q : PP | q.p ∈ S ∧ q.k ≤ 2} from
        fun hh => hq (Finset.mem_product.mpr ⟨(agrees q h).mpr hh.1, (hr q).mpr hh.2⟩)) T.a
    simp [Table.ampl, ea]

/-- Explicit formula in ramp form, truncated to first two powers. -/
public theorem explicit_ramp
    (hS : S ∈ cofinite)
    {X : ℂ → ℂ} {a : ℕ} (H : Spectral X a)
    {P : ℝ} (he : Expansion X P T.tone)
    (b : Nat.Primes → ℕ → ℝ) (hb : ∀ q : PP, q.p ∈ S → T.a q = b q.p q.k) :
    ∃ c C : ℝ, ∀ x : ℝ, 0 ≤ x → ∀ s : Finset Nat.Primes,
      (∀ p, logp p ≤ x → (p ∈ s ↔ p ∈ S)) →
      |rampSum s b x -
        (P * (4*(exp (x/2)+exp (-x/2))) + -(a:ℝ)*x^2/2 + c*x)| ≤ C := by
  obtain ⟨c,C,h⟩ := H.asymptotic he (ramp_lap T)
  obtain ⟨d,D,h'⟩ := ramp_small _ (T.hi_abs S hS)
  refine ⟨c-d,C+D,?_⟩
  intro x hx s hs
  rw [← ramp_lo T S b hb x s hs]
  cash only [h x hx, h' x hx, ramp_split T S x]

end OAI.NumberTheory.BSD.C16.Analytic
