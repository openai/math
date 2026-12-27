module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Page.Score.Score

/-!
# Three moments: finite prime prices
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Page.Score

open Real

open Finset

/-- Traces allowed, given good/bad reduction. -/
def Allowed (p : ℕ) (t d : ℤ) : Prop :=
  (d = p ∧ t.natAbs ≤ Nat.sqrt (4*p)) ∨ (d = 0 ∧ t.natAbs ≤ 1)

def l (p k : ℕ) : ℚ := 3 * k * max 0 (Logs.lo (p:ℚ) (Nat.log 2 p))
def h' (p k : ℕ) : ℚ := 3 * k * Logs.hi (p:ℚ) (Nat.log 2 p)

def rate (s : S) (p k : ℕ) (t : ℤ) : ℚ :=
  let L := l p k
  let H := h' p k
  (s.a*t +
    max (s.b*t*L^1) (s.b*t*H^1) +
    max (s.c*t*L^2) (s.c*t*H^2) / 2 +
    max (s.d*t*L^3) (s.d*t*H^3) / 6) /
    (k*(p^k)^4)

def powers (p : ℕ) := (Icc 1 6).filter (fun k => p^k ≤ 81)

def price (s : S) (p : ℕ) (d t : ℤ) : ℚ :=
  ∑ k ∈ powers p, rate s p k (powerSum t d k)

def envelope (f : ℤ → ℚ) : ℕ → ℚ
  | 0 => f 0
  | n+1 =>
    let z : ℤ := (n : ℤ)+1
    max (max (f z) (f (-z))) (envelope f n)

def cap (s : S) (p : ℕ) : ℚ :=
  let A := Nat.sqrt (4*p)
  if p < 10 then max (envelope (price s p p) A) (envelope (price s p 0) 1)
  else max (rate s p 1 A) (rate s p 1 (-A))

def primes : Finset Nat.Primes := (range (81+1)).subtype Nat.Prime

def total (s : S) : ℚ := ∑ p ∈ primes, cap s p

/-! ### Soundness -/

private theorem max_mul (t L x H : ℝ) (l : L ≤ x) (h : x ≤ H) :
    t*x ≤ max (t*L) (t*H) := by
  rcases le_total t 0 with hn|hp
  · exact le_trans (mul_le_mul_of_nonpos_left l hn) (le_max_left ..)
  · exact le_trans (mul_le_mul_of_nonneg_left h hp) (le_max_right ..)

private def y (p k : ℕ) : ℝ := 3 * log ((p:ℝ)^k)

private theorem enclosure {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    0 ≤ (l p k : ℝ) ∧ (l p k : ℝ) ≤ y p k ∧ y p k ≤ (h' p k : ℝ) := by
  have h2 : (2:ℝ) ^ Nat.log 2 p ≤ p := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : p ≠ 0)
  have h0 : 0 ≤ log p := log_nonneg (by exact_mod_cast show 1 ≤ p by omega)
  obtain ⟨hl,hh⟩ := Logs.sandwich _ _ h2
  simp only [l,h',y,log_pow,← mul_assoc,Logs.lo,Logs.hi,Logs.core,Logs.w]
  push_cast
  refine ⟨by positivity, mul_le_mul_of_nonneg_left (max_le h0 hl) (by positivity),
    mul_le_mul_of_nonneg_left hh (by positivity)⟩

private def multiplier (s : S) (p k : ℕ) : ℝ :=
  (s.a + s.b*y p k + s.c*y p k ^ 2 / 2 + s.d*y p k ^ 3 / 6) /
    (k*((p:ℝ)^k)^4)

private theorem multiplier_le (s : S) {p : ℕ} (hp : 2 ≤ p) (k : ℕ) (t : ℤ) :
    multiplier s p k * t ≤ rate s p k t := by
  obtain ⟨hp',hl,hh⟩ := enclosure hp k
  have u (b : ℚ) (j : ℕ) :
      (b:ℝ)*t*y p k ^ j ≤
        max ((b:ℝ)*t*(l p k : ℝ)^j) ((b:ℝ)*t*(h' p k : ℝ)^j) :=
    max_mul _ _ _ _ (pow_le_pow_left₀ hp' hl j)
      (pow_le_pow_left₀ (hp'.trans hl) hh j)
  simp only [multiplier, rate, div_mul_eq_mul_div]
  push_cast
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linear_combination u s.b 1 + (u s.c 2)/2 + (u s.d 3)/6

private theorem le_envelope (f : ℤ → ℚ) {n : ℕ} {t : ℤ} (ht : t.natAbs ≤ n) :
    f t ≤ envelope f n := by
  induction n with
  | zero =>
    obtain rfl : t = 0 := by omega
    rw [envelope]
  | succ n ih =>
    simp only [envelope, le_max_iff]
    rcases le_or_gt t.natAbs n with h|h
    · exact Or.inr (ih h)
    · left
      rcases show t = ↑n+1 ∨ t = -(↑n+1) by omega with rfl | rfl
      · left; exact le_rfl
      · right; exact le_rfl

private theorem powers_eq {p : ℕ} (hp : 2 ≤ p) :
    (Icc 1 81).filter (fun k => p^k ≤ 81) = powers p := by
  ext k
  simp only [mem_filter, mem_Icc, powers]
  constructor
  · rintro ⟨⟨h1,_⟩,h⟩
    refine ⟨⟨h1,?_⟩,h⟩
    by_contra! h6
    have hk : 2^7 ≤ p^k := by gcongr <;> omega
    omega
  · rintro ⟨⟨h1,h6⟩,h⟩
    exact ⟨⟨h1,by omega⟩,h⟩

private theorem powers_large {p : ℕ} (hp : 10 ≤ p) (hb : p ≤ 81) :
    powers p = {1} := by
  ext k
  simp only [powers, mem_filter, mem_Icc, mem_singleton]
  constructor
  · rintro ⟨⟨h1,_⟩,h⟩
    by_contra hne
    have hk : 10^2 ≤ p^k := by gcongr <;> omega
    omega
  · rintro rfl
    exact ⟨by decide,by simpa⟩

private theorem prime_le (s : S) {p : ℕ} (hp : 2 ≤ p) (hb : p ≤ 81)
    {t d : ℤ} (h : Allowed p t d) :
    (∑ k ∈ powers p, multiplier s p k * powerSum t d k) ≤ cap s p := by
  simp only [cap]
  split_ifs with hs
  · refine le_trans (b := (price s p d t : ℝ)) ?_ ?_
    · rw [price, Rat.cast_sum]
      exact sum_le_sum fun k _ => multiplier_le s hp k _
    · rw [Rat.cast_le, le_max_iff]
      rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
      · exact Or.inl (le_envelope _ h)
      · exact Or.inr (le_envelope _ h)
  · rw [powers_large (le_of_not_gt hs) hb, sum_singleton, powerSum]
    push_cast
    let z : ℤ := Nat.sqrt (4*p)
    have habs : (t.natAbs : ℤ) ≤ z := by
      unfold z
      norm_cast
      exact h.elim (·.2) fun hz => hz.2.trans (Nat.le_sqrt.mpr (by omega))
    calc
      _ ≤ max (multiplier s p 1 * ↑(-z)) (multiplier s p 1 * z) :=
        max_mul _ _ _ _ (Int.cast_le.mpr (by omega)) (Int.cast_le.mpr (by omega))
      _ ≤ _ := by
        rw [max_comm]
        exact max_le_max (multiplier_le s hp 1 z) (multiplier_le s hp 1 (-z))

private theorem dot_add (s : S) (f g : ℕ → ℝ) :
    dot s (fun j => f j + g j) = dot s f + dot s g := by
  unfold dot
  ring

private theorem dot_sum (s : S) {ι : Type} (u : Finset ι) (f : ℕ → ι → ℝ) :
    dot s (fun j => ∑ i ∈ u, f j i) = ∑ i ∈ u, dot s (fun j => f j i) := by
  simp [dot, mul_sum, sum_add_distrib]

theorem score_le {P : Page} {t : Nat.Primes → ℤ} (hb : P.Bounds t)
    (ha : ∀ p : Nat.Primes, Allowed p (t p) (P.det p)) (s : S) :
    dot s (P.h 3) ≤ dot s (P.arch 3) + total s + budget s := by
  refine (estimate_le hb s).trans (add_le_add ?_ le_rfl)
  simp only [estimate]
  rw [dot_add, dot_sum]
  refine add_le_add le_rfl ?_
  rw [total, Rat.cast_sum]
  refine sum_le_sum ?_
  intro p hp
  have h81 : p.val ≤ 81 := Nat.lt_succ_iff.mp (mem_range.mp (mem_subtype.mp hp))
  rw [dot_sum, powers_eq p.prop.two_le]
  refine le_trans ?_ (prime_le s p.prop.two_le h81 (ha p))
  apply le_of_eq
  refine sum_congr rfl ?_
  intro k _
  simp only [dot, multiplier, y, Nat.factorial]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem total_rank : total rank ≤ 1.10 := by decide +kernel
theorem total_lower : total lower ≤ 0.773 := by decide +kernel
theorem total_upper : total upper ≤ 0.405 := by decide +kernel

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Page.Score
