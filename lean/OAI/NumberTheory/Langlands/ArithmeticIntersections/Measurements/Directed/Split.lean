module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Raw.Rate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.Raw.Binary

/-!
# Ignoring polynomial branching at large powers
-/

public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac IsoA
open Tensor (Format)

variable {C : Ac.{0}} [Tensor C]

open Envelope

variable {H : Type} [Zero H] {p : Price C H} {good : C → Prop}
  {A B X Y : Ports C} {x : Job H A B} {y : Job H X Y}


namespace Envelope

/-- If on multiples of n the price inequality holds up to
a binary surcharge per bit on a polynomial number of pieces,
then the exact per-copy inequality holds. -/
lemma ignore_poly (n d : ℕ) (hn : 0 < n) (c : ℝ) {u v : WithBot ℝ}
    (h : ∀ m k : ℕ, 0 < m → n ∣ m → (m+1)^d ≤ 2^k →
      m • u ≤ m • v + ↑(k * c)) :
    u ≤ v := by
  rw [← cancel_n hn]
  let b := (3:ℝ)*d*c
  have aux (k : ℕ) (hk : n ≤ k) :
      k • (n • u) ≤ k • (n • v) + ↑b := by
    apply (cancel_n (hn.trans_le hk)).mp
    have e : k • (b : WithBot ℝ) = ↑(((k*3*d : ℕ) : ℝ)*c) := by
      rw [← WithBot.coe_nsmul, nsmul_eq_mul]
      simp [b, mul_assoc]
    rw [smul_add, e, ← mul_smul, ← mul_smul, ← mul_smul k k, ← mul_smul]
    apply h
    · have := hn.trans_le hk; positivity
    · exact dvd_mul_left _ _
    · have h₂ : k*k*n+1 ≤ 2^(k*3) := by
        rw [pow_mul, pow_succ, sq]
        exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_self_lt_mul_self (Nat.lt_two_pow_self))
          (hk.trans Nat.lt_two_pow_self.le) (by positivity)
      rw [pow_mul]
      exact Nat.pow_le_pow_left h₂ d
  generalize n • u = a, n • v = e at *
  cases a with
  | bot => exact bot_le
  | coe a =>
    cases e with
    | bot =>
      have hz := aux n le_rfl
      refine (cancel_n hn).mp (hz.trans ?_)
      cases n with
      | zero => omega
      | succ => rw [succ_nsmul, WithBot.add_bot, WithBot.bot_add]
    | coe e =>
      apply WithBot.coe_le_coe.mpr
      by_contra! ha
      obtain ⟨k, hk⟩ := exists_nat_gt (max (n:ℝ) (b/(a-e)))
      rw [max_lt_iff, div_lt_iff₀ (sub_pos.mpr ha)] at hk
      have hz := aux k (by exact_mod_cast hk.1.le)
      rw [← WithBot.coe_nsmul, ← WithBot.coe_nsmul, ← WithBot.coe_add, WithBot.coe_le_coe,
        nsmul_eq_mul, nsmul_eq_mul] at hz
      linarith

private lemma balanced {L : Type} [Finite L] (g : Set L → WithBot ℝ) (c : ℝ) (z : WithBot ℝ)
    (he : g ∅ ≤ z) (hs : ∀ i, g {i} ≤ z)
    (hu : ∀ s t, Disjoint s t → g (s ∪ t) ≤ max (g s) (g t) + ↑c)
    {k : ℕ} (hk : Nat.card L ≤ 2^k) :
    g Set.univ ≤ z + ↑(k*c) := by
  classical
  let := Fintype.ofFinite L
  suffices ∀ n : ℕ, ∀ s : Finset L, s.card ≤ 2^n → g s ≤ z + ↑(n*c) from by
    simpa using this k Finset.univ (by simpa [Nat.card_eq_fintype_card] using hk)
  intro n
  induction n with
  | zero =>
    intro s e
    simp only [Nat.cast_zero, zero_mul, WithBot.coe_zero, add_zero]
    rw [pow_zero] at e
    rcases e.eq_or_lt with e|e
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp e
      simpa using hs i
    · rw [Finset.card_eq_zero.mp (show s.card = 0 by omega)]
      simpa using he
  | succ n ih =>
    intro s e
    rw [pow_succ] at e
    obtain ⟨t, ht, et⟩ := Finset.exists_subset_card_eq (min_le_right (2^n) s.card)
    have h₁ := ih t (by omega)
    have h₂ := ih (s \ t) (by rw [Finset.card_sdiff_of_subset ht]; omega)
    rw [Finset.coe_sdiff] at h₂
    rw [Nat.cast_succ, add_mul, one_mul, WithBot.coe_add, ← add_assoc,
      ← Set.union_sdiff_cancel (Finset.coe_subset.mpr ht)]
    exact (hu _ _ disjoint_sdiff_self_right).trans (add_le_add (max_le h₁ h₂) le_rfl)

private lemma support (x : Job H A B) :
    ∃ w : Finset (H × ℝ), w.Nonempty ∧ A.On w ∧ B.On w ∧ x.F.On w := by
  classical
  let vs (P : Ports C) := Finset.univ.image (fun i => ((0:H), P.time i))
  refine ⟨insert (0,0) (vs A ∪ vs B ∪ x.F.support), Finset.insert_nonempty ..,
    fun i => ?_, fun i => ?_, Format.on_iff.mpr ?_⟩
  · simp [vs]
  · simp [vs]
  · exact Finset.subset_union_right.trans (Finset.subset_insert ..)

end Envelope

namespace Price.Raw

variable (hp : p.Raw good)
include hp

/-- A rate on a power can be bounded by partitioning labels,
at cost proportional to the binary depth. -/
lemma refine_power (hx : x.Ok good) :
    ∃ c : ℝ,
    ∀ (r : Shape) (y : Job H (A.pow r) (B.pow r)), y = x.pow r →
    ∀ (P : Set y.L) (t : ℝ) (z : WithBot ℝ)
      {L : Type} [Finite L] (tag : y.L → L)
      (k : ℕ), Nat.card L ≤ 2^k →
    (∀ i : L, (y.mask (P ∩ tag ⁻¹' {i})).val p.stripped + ↑t ≤ z) →
    (y.mask P).val p.stripped + ↑t ≤ z + ↑(k*c) := by
  obtain ⟨w, hw, ha, hb, hf⟩ := support x
  obtain ⟨c, _, h⟩ := hp.binary w hw A.shape B.shape
  refine ⟨c, ?_⟩
  intro r y ey P t z L _ tag k hk hpiece
  have hy : y.Ok good := ey.symm ▸ hp.base.pow_ok hx r
  have hwF : y.F.On w := by subst y; exact fun _ hh _ _ _ => hf hh _ _
  let Q (s : Set L) := P ∩ tag ⁻¹' s
  have qu : Q Set.univ = P := by simp [Q]
  rw [← qu]
  refine balanced (fun s => (y.mask (Q s)).val p.stripped + ↑t) c z ?_ hpiece ?_ hk
  · simp [Q,Job.mask,Job.val]
    change p.val _ _ _ _ 0 + _ ≤ _
    rw [hp.zero hy.source hy.target, WithBot.bot_add]; exact bot_le
  · intro s u hsu
    have e : (Q (s ∪ u)).indicator y.f = (Q s).indicator y.f + (Q u).indicator y.f := by
      rw [show Q (s ∪ u) = Q s ∪ Q u by simp [Q, Set.inter_union_distrib_left]]
      exact Set.indicator_union_of_disjoint
        (Set.disjoint_left.mpr fun _ h₁ h₂ => Set.disjoint_left.mp hsu h₁.2 h₂.2) _
    simp only [Job.mask,Job.val]
    rw [e, max_add_add_right, add_right_comm _ (t : WithBot ℝ)]
    exact add_le_add (h (Job.mask_ok hy _).forget (Job.mask_ok hy _).forget
      ha hb hwF rfl rfl) le_rfl

end Price.Raw

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
