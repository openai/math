module
public import OAI.NumberTheory.HeckeWeil.G.Match
public import OAI.NumberTheory.HeckeWeil.G.Expand
public import OAI.NumberTheory.HeckeWeil.G.Durable

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

open OAI.NumberTheory.HeckeWeil.AR Finset
open scoped BigOperators

variable {P : Type} {ν : P → ℝ} {S : Bare ν} {T : Tests S} {h : HeightFn S}

namespace Proto

variable (H : Proto T h)

/-- Packets can be matched on powers with O(√n) squared distance,
padding with zero-cost packets. -/
def Tracks (H : Proto T h) (p q : Packet S.X) : Prop :=
  ∃ K : ℝ, ∀ n : ℕ, ∃ (A : S.F) (x y : S.X A) (r s : Packet S.X),
    H.price r = 0 ∧ H.price s = 0 ∧
    packet x = n • p + r ∧ packet y = n • q + s ∧
    dist x y ^ 2 ≤ √n * K

namespace Tracks
variable {H} {p q : Packet S.X}

lemma symm (t : H.Tracks p q) : H.Tracks q p := by
  obtain ⟨K, t⟩ := t
  refine ⟨K, fun n => ?_⟩
  obtain ⟨A, x, y, r, s, hr, hs, hx, hy, d⟩ := t n
  exact ⟨A, y, x, s, r, hs, hr, hy, hx, by rwa [dist_comm]⟩

lemma le (t : H.Tracks p q) : H.price p ≤ H.price q := by
  by_contra! bad
  obtain ⟨a, ha, hp⟩ := WT.between bad
  obtain ⟨b, hq, hb⟩ := WT.between ha
  obtain ⟨C, -, cost⟩ := H.durable hp
  obtain ⟨K, t⟩ := t
  -- Comparing the cost gap against the tracking bound.
  have g : 0 < a - b := sub_pos.mpr (WithTop.coe_lt_coe.mp hb)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (C ^ 2 * K / (a - b) ^ 2))
  obtain ⟨hn, e⟩ := max_lt_iff.mp hn
  obtain ⟨A, x, y, r, s, -, hs, hx, hy, d⟩ := t (n ^ 2)
  have e₁ := cost (n ^ 2) r x y hx
  change _ ≤ h y at e₁
  rw [← H.price_packet, hy, map_add, hs, add_zero, map_nsmul, ← WT.cast_nat_mul] at e₁
  have e₂ := e₁.trans (WT.mul_le (by positivity) hq.le)
  rw [← WithTop.coe_mul, WithTop.coe_le_coe] at e₂
  rw [Nat.cast_pow, Real.sqrt_sq hn.le] at d e₂
  have e₃ : n * (a - b) ≤ C * dist x y := by
    rw [dist_comm]
    apply le_of_mul_le_mul_left _ hn
    linarith
  have e₄ := pow_le_pow_left₀ (by positivity) e₃ 2
  rw [mul_pow C] at e₄
  linarith [mul_le_mul_of_nonneg_left d (sq_nonneg C),
    mul_lt_mul_of_pos_left ((div_lt_iff₀ (sq_pos_of_pos g)).mp e) hn]

lemma eq (t : H.Tracks p q) : H.price p = H.price q := le_antisymm t.le t.symm.le

end Tracks

variable {A : S.F}

lemma tracks_stack (I : Slots) (x : I → S.X A) :
    H.Tracks (Fintype.card I • packet (stack I x)) (∑ i, packet (x i)) := by
  refine ⟨√(Fintype.card I) * ∑ i, size (G.dev (x i)) ^ 2, ?_⟩
  intro n
  let N := n * Fintype.card I
  obtain ⟨J, B, C, y, k, e, ey, tot, var⟩ := expand_packet I x N
  let z := powPt (S.X.o A) N
  have hz : H.price (packet z) = 0 := by
    rw [packet_powPt, map_nsmul, H.price_packet, H.zero, smul_zero]
  -- Match across deterministic and empirical counts, with extra zero copies z.
  have m (j : J) :
      Match (packet (y j ⊗ᵍ z)) (n • (∑ i, packet (x i)) + packet z)
        (∑ i, |↑(k j i) - (n : ℝ)| * size (G.dev (x i)) ^ 2) := by
    have sumN : (∑ _ : I, n) = N := by simp [N, Nat.mul_comm]
    rw [packet_ten, ey, packet_powPt, smul_sum]
    simpa only [sumN, tot] using Match.counts x (k j) (fun _ => n)
  choose w t ew dw using fun j => (m j).realize
  -- The per-path scalar correction is another zero-cost padding in disguise.
  let pad := packet (stack J (fun j => (anchor (t j) : S.X S.F.unit)))
  refine ⟨_, stack J (fun j => y j ⊗ᵍ z), stack J (fun j => shift (w j) (t j)),
    packet (S.X.o C) + packet z, packet z + pad, ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_add, hz, add_zero, H.price_packet, H.zero]
  · rw [map_add, hz, zero_add]; exact H.ticks ..
  · rw [packet_stack_ten, e, add_assoc, ← mul_smul]
  · rw [packet_shift_stack _ w ew, add_comm, add_assoc]
  · rw [dist_sq_stack]
    refine (expect_le_expect (fun j _ => dw j)).trans ?_
    rw [expect_sum_comm, ← mul_assoc, ← Real.sqrt_mul (by positivity), ← Nat.cast_mul, mul_sum]
    have rat : (N : ℝ) / Fintype.card I = n := by
      unfold N
      rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]
    rw [rat] at var
    refine sum_le_sum fun i _ => ?_
    rw [← expect_mul]
    exact mul_le_mul_of_nonneg_right (expect_abs_le_sqrt (var i)) (sq_nonneg _)

include H in
theorem average (I : Slots) (x : I → S.X A) :
    h (stack I x) = ↑((Fintype.card I : ℝ)⁻¹) * ∑ i, h (x i) := by
  have e := (H.tracks_stack I x).eq
  simp only [map_nsmul, map_sum, H.price_packet, ← WT.cast_nat_mul] at e
  rw [← e, WT.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

end OAI.NumberTheory.HeckeWeil.G.Proto
