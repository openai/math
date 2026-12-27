module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cov
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.BitDeck.Entropy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Score.Distance

/-!
# List and disagreement estimates for readings
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Obs

/-- String space over a prime-size alphabet. Includes binary
and residue alphabets. -/
def Radix (α : Type) := ∃ p l : ℕ, p.Prime ∧ Nat.card α = p ^ l

theorem BitSpace.radix (α : Type) [BitSpace α] : Radix α := by
  obtain ⟨l, h⟩ := BitSpace.pow2 (α := α)
  exact ⟨2, l, Nat.prime_two, h⟩

theorem Radix.of_prime_pow {α : Type} {q k : ℕ} (hq : IsPrimePow q)
    (h : Nat.card α = q ^ k) : Radix α := by
  obtain ⟨p, i, hp, -, rfl⟩ := (isPrimePow_nat_iff _).mp hq
  exact ⟨p, i * k, hp, by rw [h, pow_mul]⟩

theorem Radix.finAlphabet {α : Type} (h : Radix α) : FinAlphabet α := by
  obtain ⟨p, l, hp, e⟩ := h
  exact ⟨by rw [e]; exact pow_pos hp.pos _⟩

theorem Radix.digits {α : Type} [FinAlphabet α] (h : Radix α) (o p : Obs α) :
    ∃ q l i j : ℕ, 1 < q ∧ Nat.card α = q ^ l ∧ o.Digits q i ∧ p.Digits q j := by
  obtain ⟨q, l, hq, e⟩ := h
  obtain ⟨x⟩ := FinAlphabet.nonempty α
  have u (w : Obs α) : ∃ i, w.Digits q i := by
    have d : Nat.card w.Output ∣ q ^ l := ⟨_, e.symm.trans (w.card_output x)⟩
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hq).mp d
    exact ⟨_, (digits_iff ..).mpr hi⟩
  exact ⟨q, l, _, _, hq.one_lt, e, (u o).choose_spec, (u p).choose_spec⟩

end BSD.Obs

namespace BSD.P2.H.BitDeck
open Obs Real

attribute [local instance] FinAlphabet.finite

variable {A : Arith} (D : BitDeck A)
variable {α β : Type}

section
variable [FinAlphabet α] [FinAlphabet β] (hα : Radix α)
include hα

private theorem entropy_dist [Fintype α] (o p : Obs α) :
    (D.read o).d₂ (D.read p) ≤ √(o.joint p - o.entropy) + √(o.joint p - p.entropy) := by
  obtain ⟨q, l, i, j, hq, _, ho, hp⟩ := hα.digits o p
  exact D.entropy_distance hq ho hp

variable {o p : Obs α} {d : ℕ}

theorem mutual_list (h : o.ListBound p d) (k : p.ListBound o d) :
    (D.read o).d₂ (D.read p) ≤ 2 * √(log d) := by
  let := Fintype.ofFinite α
  rw [two_mul]
  exact (D.entropy_dist hα o p).trans
    (add_le_add (sqrt_le_sqrt (by rw [joint_comm]; exact joint_list _ _ k))
      (sqrt_le_sqrt (joint_list _ _ h)))

theorem one_list (h : o.ListBound p d) :
    (D.read o).d₂ (D.read p) ≤ √(log d) + √(p.entropy - o.entropy + log d) := by
  let := Fintype.ofFinite α
  have e := joint_list _ _ h
  rw [add_comm]
  exact (D.entropy_dist hα o p).trans
    (add_le_add (sqrt_le_sqrt (by linarith)) (sqrt_le_sqrt e))

theorem pairing_list (h : o.ListBound p d) :
    |(D.read o).inner (D.read p) - o.entropy| ≤ log d + √(log d)*√p.entropy := by
  obtain ⟨q, l, i, j, hq, e, ho, hp⟩ := hα.digits o p
  rw [abs_of_nonpos (sub_nonpos.mpr (D.pairing_upper hq e ho hp))]
  let := Fintype.ofFinite α
  have ha : 0 ≤ o.joint p - o.entropy := sub_nonneg.mpr
    ((p.le_joint o).trans (joint_comm ..).le)
  have hb := sub_nonneg.mpr (o.le_joint p)
  have w := pow_le_pow_left₀ (Score.d₂_nonneg ..) (D.entropy_dist hα o p) 2
  rw [Score.d₂_sq_inner (D.read_l2 _) (D.read_l2 _), inner_read_self, inner_read_self,
    add_sq, sq_sqrt ha, sq_sqrt hb] at w
  refine le_trans ?_ (add_le_add (joint_list _ _ h)
    (mul_le_mul (sqrt_le_sqrt (joint_list _ _ h))
      (sqrt_le_sqrt (show o.joint p - o.entropy ≤ p.entropy by linarith [joint_le o p]))
      (by positivity) (by positivity)))
  linarith

theorem dist_disagreement {f g : α → β} (hf : Slice f) (hg : Slice g)
    (r : ℝ) (hr : (Nat.card {x // f x ≠ g x} : ℝ) ≤ r * Nat.card α) :
    (D.peek f).d₂ (D.peek g) ^ 2 ≤ 128 * √r * log (Nat.card β) := by
  let := Fintype.ofFinite α
  have h := joint_predict (watch f) (watch g) (fun x => f x ≠ g x)
    (fun x y hx hy he => (hf.watch_rel ..).mpr
      (by push Not at hx hy; rw [hx, hy]; exact (hg.watch_rel ..).mp he))
    r hr
  have hn := le_joint (watch f) (watch g)
  have w := D.entropy_dist hα (watch f) (watch g)
  rw [hf.entropy_watch, hg.entropy_watch] at w h
  rw [hg.entropy_watch] at hn
  apply (pow_le_pow_left₀ (Score.d₂_nonneg ..) w 2).trans
  rw [← two_mul, mul_pow, sq_sqrt (sub_nonneg.mpr hn)]
  linarith

end

variable [BitSpace α] [BitSpace β]

theorem list_distance (o p : Obs α) (d : ℕ) (h : o.ListBound p d) :
    (D.read o).d₂ (D.read p) ≤ √(Real.log d) + √(p.entropy - o.entropy + Real.log d) := by
  exact D.one_list (BitSpace.radix _) h

theorem disagreement {f g : α → β} (hf : Slice f) (hg : Slice g) (p : ℝ)
    (hp : (Nat.card {x // f x ≠ g x} : ℝ) ≤ p * Nat.card α) :
    (D.peek f).d₂ (D.peek g) ^ 2 ≤ 128 * √p * Real.log (Nat.card β) := by
  exact D.dist_disagreement (BitSpace.radix _) hf hg p hp

end BSD.P2.H.BitDeck

end OAI.NumberTheory.BirchSwinnertonDyer
