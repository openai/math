module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Regulator.Asym
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Losses

/-!
# Price consequences of the secant certificate

Regularity implies summability of the losses relative to generic price.
In particular we may omit measured primes when computing this price at
the support argument in a comparison. The eventual bound for a comparison
follows. In dilating families a many-primes argument yields homogeneity.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Regulator

open Filter
open scoped Topology

variable {N L : Type} [Finite L] {B : Samples N}
variable {R : Regulator B} [R.Law]

theorem Asym.bound {A : Account} {F : Set Nat.Primes} {x : ℝ → B.Pack L} {y} {c}
    (h : R.Asym A F x y c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ F, ∀ i,
      (x δ p i).price ≤ (δ : EReal) * ((∑ p ∈ A.E, B.av p y) + c + ε)
        + ((1 - δ * A.rate : ℝ) : EReal) * B.price (x 0) := by
  filter_upwards [h he, Ioc_mem_nhdsGT (one_div_pos.mpr A.rate_pos)] with δ hh hd
  intro p hp i
  have w : δ * A.rate ∈ Set.Icc 0 1 :=
    ⟨mul_nonneg hd.1.le A.rate_pos.le, (le_div_iff₀ A.rate_pos).mp hd.2⟩
  have k := (hh w p hp i).price (B.loc p i).bookLaw
  rw [Probe.price_shift, Weight.pair_ebary] at k
  have pos := EReal.coe_nonneg.mpr hd.1.le
  have hdra : ((δ * A.rate : ℝ) : EReal) * (R.draw A y p i).price ≤
      (δ : EReal) * (∑ p ∈ A.E, B.av p y) := by
    apply (mul_le_mul_of_nonneg_left (B.le_price ..) (EReal.coe_nonneg.mpr w.1)).trans
    rw [EReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (R.draw_bound A y) pos
  have hx := k.trans (add_le_add (mul_le_mul_of_nonneg_left (B.le_price ..)
    (EReal.coe_nonneg.mpr (sub_nonneg.mpr w.2))) hdra)
  have h' := add_le_add hx (le_refl ((δ * (c + ε) : ℝ) : EReal))
  rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at h'
  refine h'.trans_eq ?_
  rw [add_assoc, EReal.coe_mul (x := δ), EReal.coe_add, add_comm,
    ← EReal.left_distrib_of_nonneg_of_ne_top pos (by simp), ← add_assoc]

private lemma rate_le {A : Account} {x y : B.Pack L} {c}
    (hx : R.Safe x) (h : R.Asym A Set.univ (fun _ => x) y c) :
    (A.rate : EReal) * B.price x ≤ (∑ p ∈ A.E, B.av p y) + c :=
  cancel_secant hx.lt_top A.rate_pos fun _ he =>
    (h.bound he).mono fun _ hh => B.price_le (fun p => hh p trivial)

theorem Regular.losses {x : B.Pack L} (h : R.Regular x) :
    ∃ c : ℝ, ∀ E : Finset Nat.Primes,
      E.card * B.price x ≤ (∑ p ∈ E, B.av p x) + c := by
  obtain ⟨c, hc⟩ := h.asym
  refine ⟨max c 0, fun E => ?_⟩
  obtain rfl | he := E.eq_empty_or_nonempty
  · simp
  apply le_trans _ (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (le_max_left c 0)))
  simpa using rate_le h.safe (hc (.standard he) rfl)

theorem Compare.bound {E} {x : ℝ → B.Pack L} {y} {c}
    (h : R.Compare E x y c) (e : E.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      B.price (x δ) ≤ (δ : EReal) * ((∑ p ∈ E, B.av p y) + c + ε)
        + ((1 - δ * E.card : ℝ) : EReal) * B.price (x 0) := by
  filter_upwards [(h.asym e).bound he,
    (h.regular e).filter_mono (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)] with δ hh hr
  simpa only [Account.standard_E, Account.standard_rate] using
    B.price_le_of_losses hr.losses (E.finite_toSet.infinite_compl) hh

private lemma price_le {x : ℝ → B.Pack L} (h : R.Dil x)
    {t b : ℝ} (ht : 0 < t) (hb : 0 ≤ b) :
    (t : EReal) * B.price (x b) ≤ B.price (x (t * b)) := by
  obtain ⟨c, hc⟩ := h.asym hb
  refine of_many (c := c) Set.infinite_univ fun E he _ => ?_
  rw [← mul_assoc, mul_comm (E.card : EReal), ← EReal.coe_natCast, ← EReal.coe_mul]
  exact (rate_le (h.safe hb) (hc ⟨E,t,he,ht⟩)).trans
    (add_le_add (B.sum_av_le ..) le_rfl)

theorem Dil.price {x : ℝ → B.Pack L} (h : R.Dil x)
    {t b : ℝ} (ht : 0 < t) (hb : 0 ≤ b) :
    B.price (x (t * b)) = (t : EReal) * B.price (x b) := by
  refine le_antisymm ?_ (price_le h ht hb)
  have H := mul_le_mul_of_nonneg_left
    (price_le h (inv_pos.mpr ht) (mul_nonneg ht.le hb))
    (EReal.coe_nonneg.mpr ht.le)
  rwa [inv_mul_cancel_left₀ ht.ne', ← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ht.ne',
    EReal.coe_one, one_mul] at H

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Regulator
