module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples

/-! Some bookkeeping for aggregating prices across samples. -/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF

open Filter
open scoped Topology

lemma cancel_scaling {x y : EReal} {r : ℝ} (hr : 0 < r)
    (h : (r : EReal) * x ≤ (r : EReal) * y) : x ≤ y := by
  have h' := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_pos.mpr hr).le)
  rwa [← mul_assoc, ← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hr.ne',
    EReal.coe_one, one_mul, one_mul] at h'

/-- Secant manipulation, including the case of infinite values. -/
lemma cancel_secant {x y : EReal} {r : ℝ} (hx : x < ⊤) (hr : 0 < r)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      x ≤ ((δ : ℝ) : EReal) * (y + ε) + ((1 - δ * r : ℝ) : EReal) * x) :
    (r : EReal) * x ≤ y := by
  cases x with
  | bot => simp [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hr)]
  | top => exact hx.false.elim
  | coe a =>
    rw [← EReal.coe_mul]
    by_contra! hf
    obtain ⟨b, hy, hb⟩ := EReal.exists_between_coe_real hf
    replace hb : b < r * a := EReal.coe_lt_coe_iff.mp hb
    obtain ⟨ε, e, e'⟩ := exists_between (sub_pos.mpr hb)
    obtain ⟨δ, hh, hd⟩ := ((h ε e).and self_mem_nhdsWithin).exists
    change 0 < δ at hd
    have k := hh.trans (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add hy.le le_rfl) (EReal.coe_nonneg.mpr hd.le)) le_rfl)
    rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at k
    nlinarith

/-- A per-prime loss bound on all finite sets forces no loss. -/
lemma of_many {p q : EReal} {c : ℝ} {F : Set Nat.Primes} (hf : F.Infinite)
    (h : ∀ E : Finset Nat.Primes, E.Nonempty → (E : Set Nat.Primes) ⊆ F →
      E.card * p ≤ E.card * q + (c : EReal)) :
    p ≤ q := by
  by_contra! hh
  obtain ⟨a, hq, hap⟩ := EReal.exists_between_coe_real hh
  obtain ⟨b, hab, hp⟩ := EReal.exists_between_coe_real hap
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (c / (b - a)))
  obtain ⟨E, hE, hs⟩ := hf.exists_subset_card_eq n
  subst n
  have he := Finset.card_pos.mp (Nat.cast_pos.mp ((max_lt_iff.mp hn).1))
  have pos : 0 ≤ (E.card : EReal) := by positivity
  have k := ((mul_le_mul_of_nonneg_left hp.le pos).trans (h E he hE)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hq.le pos) le_rfl)
  rw [← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at k
  rw [max_lt_iff, div_lt_iff₀ (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hab))] at hn
  linarith

namespace Samples

variable {N L : Type} (B : Samples N) [Finite L]

lemma av_le {x : B.Pack L} {p} {q : EReal} (h : ∀ i, (x p i).price ≤ q) :
    B.av p x ≤ q := by
  by_contra! hh
  obtain ⟨a, ha, ha'⟩ := EReal.exists_between_coe_real hh
  refine ha'.not_ge (iInf_le_of_le (fun _ => a) (iInf_le_of_le (.const _)
    (iInf_le_of_le (fun i => (h i).trans ha.le) ?_)))
  simp

lemma av_le_price (p) (x : B.Pack L) : B.av p x ≤ B.price x :=
  B.av_le (B.le_price x p)

lemma sum_av_le (E : Finset Nat.Primes) (x : B.Pack L) :
    ∑ p ∈ E, B.av p x ≤ E.card * B.price x := by
  rw [← EReal.nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun _ _ => B.av_le_price ..

lemma price_le_of_losses {x : B.Pack L} {q : EReal}
    (hx : ∃ c : ℝ, ∀ E : Finset Nat.Primes, E.card * B.price x ≤ (∑ p ∈ E, B.av p x) + c)
    {F : Set Nat.Primes} (hf : F.Infinite) (h : ∀ p ∈ F, ∀ i, (x p i).price ≤ q) :
    B.price x ≤ q := by
  obtain ⟨_, hc⟩ := hx
  refine of_many hf fun E _ he => (hc E).trans (add_le_add ?_ le_rfl)
  rw [← EReal.nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun p hp => B.av_le (h p (he hp))

end Samples
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
