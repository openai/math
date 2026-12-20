module

public import OAI.NumberTheory.BSD.C02.Courier.Forms

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02
open scoped NumberField
open Set

variable {α ι K : Type} [Field K] [NumberField K] {p : Nat.Primes}
variable {d M m : ℕ}

lemma boxWeight_nonneg (hd : 0 < d) (hM : 0 < M) (hdvd : p.val^m ∣ M) :
    0 ≤ boxWeight p d M m := by
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have pp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have h : (p.val : ℝ)^m ≤ M := by exact_mod_cast Nat.le_of_dvd hM hdvd
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at hl
  rw [boxWeight, sub_nonneg, le_div_iff₀ (Real.log_pos pp)]
  exact hl.trans (le_mul_of_one_le_left (Real.log_nonneg (by exact_mod_cast hM)) d1)

lemma box_degree [Fintype ι] (b : Module.Basis ι ℤ (𝓞 K)) :
    Fintype.card ι = Module.finrank ℚ K := by
  rw [← NumberField.RingOfIntegers.rank, Module.finrank_eq_card_basis b]

omit [NumberField K] in
lemma BoxFits.comp {b : Module.Basis ι ℤ (𝓞 K)} {z : α → 𝓞 K}
    (hz : BoxFits b M z) {β : Type} (f : β → α) :
    BoxFits b M (z ∘ f) := by
  intro i
  obtain ⟨c, hc⟩ := hz i
  exact ⟨c, fun _ => hc _⟩

namespace Courier

/-- Parameters of the packing scheme for discount coefficient
`dm-m+d*(m+k)/n ≤ boxWeight p d M m + δ`. Here we charge full
`m+k` for the combined test (instead of just `k`); the added
`d*m/n` is still negligible. -/
lemma pack_params (d : ℕ) (hM : 0 < M) (hdvd : p.val^m ∣ M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B n k : ℕ, 0 < n ∧ 0 < B ∧ M = p.val^m * B ∧ B^n ≤ p.val^k ∧
      n * (d * (m : ℝ) - m) + d * ((m : ℝ) + k) ≤ n * (boxWeight p d M m + δ) := by
  obtain ⟨B, rfl⟩ := hdvd
  have hB : 0 < B := Nat.pos_of_mul_pos_left hM
  have b1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have b0 := zero_lt_one.trans_le b1
  have pp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have p0 := zero_lt_one.trans pp
  have pl := Real.log_pos pp
  have bl := Real.log_nonneg b1
  obtain ⟨n, hn⟩ := exists_nat_gt (d * ((m : ℝ) + 1) / δ)
  let r := n * (Real.log B / Real.log p.val)
  let k := ⌈r⌉₊
  refine ⟨B, n, k, ?_, hB, rfl, ?_, ?_⟩
  · have np : (0 : ℝ) < n := (by positivity : 0 ≤ d * ((m : ℝ)+1) / δ).trans_lt hn
    exact_mod_cast np
  · have hk : (B : ℝ)^n ≤ (p.val : ℝ)^k := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, ← div_le_iff₀ pl, mul_div_assoc]
      exact Nat.le_ceil r
    exact_mod_cast hk
  · have hk : (k : ℝ) < r + 1 := Nat.ceil_lt_add_one (by unfold r; positivity)
    rw [boxWeight, Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) b0.ne',
      Real.log_pow, mul_div_assoc, add_div, mul_div_cancel_right₀ _ pl.ne']
    rw [div_lt_iff₀ hδ] at hn
    have := mul_le_mul_of_nonneg_left hk.le (Nat.cast_nonneg (α := ℝ) d)
    unfold r at this
    linarith

/-- Combine n coordinate values into one. -/
@[expose]
def packed {n : ℕ} (B : ℕ) (f : Fin n → ℤ) : ℤ :=
  ∑ i, (B : ℤ)^i.val * f i

variable {n B : ℕ}

private lemma pack_bound (hB : 0 < B) (f : Fin n → ℤ) (hf : ∀ i, |f i| < B) :
    |packed B f| < (B : ℤ)^n ∧ (packed B f = 0 → ∀ i, f i = 0) := by
  have b0 : (0 : ℤ) < B := by exact_mod_cast hB
  induction n with
  | zero => simp [packed]
  | succ n ih =>
    let g : Fin n → ℤ := fun i => f i.succ
    have e : packed B f = f 0 + B * packed B g := by
      simp [packed, Fin.sum_univ_succ, g, pow_succ', mul_assoc, Finset.mul_sum]
    obtain ⟨small, exact'⟩ := ih g (fun _ => hf _)
    rw [e]
    constructor
    · refine (abs_add_le ..).trans_lt ?_
      rw [abs_mul, abs_of_pos b0, pow_succ']
      have s : 1 + |packed B g| ≤ (B : ℤ)^n := by omega
      exact (add_lt_add_left (hf 0) _).trans_le
        (by simpa [mul_add] using mul_le_mul_of_nonneg_left s b0.le)
    · intro e'
      have pg : packed B g = 0 := by
        by_contra h
        have h1 : (1 : ℤ) ≤ |packed B g| := abs_pos.mpr h
        have hx : |(B : ℤ) * packed B g| < B := by
          rw [eq_neg_of_add_eq_zero_right e', abs_neg]
          exact hf 0
        rw [abs_mul, abs_of_pos b0] at hx
        exact hx.not_ge (le_mul_of_one_le_right b0.le h1)
      rw [pg, mul_zero, add_zero] at e'
      exact Fin.cases e' (exact' pg)

/-- Recovery for one coordinate. -/
lemma unpacked {k : ℕ} (hB : 0 < B) (hk : B^n ≤ p.val^k)
    (x y : Fin n → ℤ)
    (small : ∀ i, |y i - x i| < (p.val : ℤ)^m * B)
    (localEq : ∀ i, (x i : ZMod (p.val^m)) = y i)
    (total : (packed B x : ZMod (p.val^(m+k))) = packed B y) :
    ∀ i, x i = y i := by
  have pp := p.property.pos
  have pm : 0 < (p.val : ℤ)^m := by positivity
  simp only [ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow] at localEq total
  choose f hf using localEq
  have sf (i) : |f i| < B := by
    have h := small i
    rw [hf, abs_mul, abs_of_pos pm, mul_lt_mul_iff_right₀ pm] at h
    exact h
  obtain ⟨sp, recov⟩ := pack_bound hB f sf
  have eqn : packed B y - packed B x = (p.val : ℤ)^m * packed B f := by
    simp only [packed, ← Finset.sum_sub_distrib, ← mul_sub, hf]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  rw [pow_add, eqn, mul_dvd_mul_iff_left pm.ne'] at total
  have z := Int.eq_zero_of_abs_lt_dvd total (sp.trans_le (by exact_mod_cast hk))
  intro i
  symm
  rw [← sub_eq_zero, hf, recov z, mul_zero]

end Courier
end OAI.NumberTheory.BSD.C02
