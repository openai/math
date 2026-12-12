module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window.Credit
public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Spanning by correction terms

Fix the parameters. We consider matrix expressions depending on a window test, i.e. a
matrix for every test. Our goal is an integral linear combination (with bounded coefficients)
of correction terms, representing the bit modulo a subgroup of errors (tagged + slow) for
every test. We work throughout with the predicate that such a representation exists. This
avoids any large explicit sums; it is easy to give bounds for the magnitudes of coefficients
during recursive expansions.

In this file we show that every fast coefficient of the relevant degrees is representable.
The bit identity will then complete the construction (`Template.lean`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

universe u v

open Series

/-- Parameters for the spanning proof. `d := 2 * m * B` slots will be assigned. -/
structure Problem (C : Type u) where
  t : C → ℝ
  a : ℝ
  b : ℝ
  ha : 0 < a
  hab : a ≤ b
  B : ℕ
  m : ℕ
  k : ℕ
  hm : 0 < m
  hk : 0 < k
  hk' : k = 2 * (2 * m * B)
  span (i j : C) : t i - t j < ((2 * m * B : ℕ) : ℝ) * b
  terms : Finset (Term B)
  mem_terms (e) : e ∈ terms ↔ Term.Bounds m k e

namespace Series

variable {α R : Type*} [Ring R]

theorem coeff_empty_iterate_D (n : ℕ) (x : α) (f : Series α R) :
    coeff 0 ((D x)^[n] f) = coeff (Multiset.replicate n x) f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, coeff_D, Multiset.replicate_succ]

end Series

namespace Problem

variable {C : Type u} (q : Problem C)

/-- Number of slots to assign. -/
def d : ℕ := 2 * q.m * q.B

theorem k_eq : q.k = 2 * q.d := q.hk'

variable [Fintype C] [DecidableEq C]

/-- One window test for this problem, including the coefficient ring. -/
structure Test where
  R : Type v
  [ring : Ring R]
  T : Letter q.B → Matrix C C R
  p : Pot C R
  data : WindowTest q.t q.a q.b q.m T p

attribute [instance] Test.ring

/-- A matrix for each test. -/
abbrev Family := (x : q.Test) → Matrix C C x.R

/-- The error subgroup consists of matrices with full credit, plus matrices of slow
displacement (both of bounded degree). -/
def err (x : q.Test) : AddSubgroup (Matrix C C x.R) :=
  x.p.grade (2 * q.k) q.m ⊔
    (x.p.grade (2 * q.k) 0 ⊓ slope .slow q.t q.a (2 * q.k))

/-- A family has a representation by correction terms at a given log cost. -/
def Good (n : ℕ) (f : q.Family) : Prop :=
  ∃ c : Term q.B → ℤ, (∀ e, (c e).natAbs ≤ 2 ^ n) ∧
    ∀ x, f x - ∑ e ∈ q.terms, c e • e.eval q.t q.a q.b x.T ∈ q.err x

variable {q}
variable {f g : q.Family} {n : ℕ}

theorem Test.comm (x : q.Test) (l k : Letter q.B) : Commute (x.T l) (x.T k) :=
  x.data.commute (x.data.letter_pool _) (x.data.letter_pool _)

theorem good_of_err (hf : ∀ x, f x ∈ q.err x) : q.Good n f :=
  ⟨fun _ => 0, by simp, fun x => by simpa using hf x⟩

theorem good_of_term (e : Term q.B) (he : Term.Bounds q.m q.k e)
    (hf : ∀ x, f x = e.eval q.t q.a q.b x.T) : q.Good 0 f := by
  classical
  refine ⟨(fun t => if t = e then 1 else 0), ?_, ?_⟩
  · intro t
    by_cases t = e <;> simp [*]
  · intro x
    simp [ite_smul, (q.mem_terms e).mpr he, hf]

theorem Good.mono (hf : q.Good n f) {n' : ℕ} (h : n ≤ n') : q.Good n' f := by
  obtain ⟨c, hc, hcf⟩ := hf
  exact ⟨c, fun e => (hc e).trans (Nat.pow_le_pow_right (by decide) h), hcf⟩

theorem Good.congr (hf : q.Good n f) (h : ∀ x, f x = g x) : q.Good n g := by
  rwa [← funext h]

theorem Good.neg (hf : q.Good n f) : q.Good n (-f) := by
  obtain ⟨c, hc, hcf⟩ := hf
  refine ⟨(fun e => -c e), by simpa using hc, ?_⟩
  intro x
  simpa [neg_smul, sub_eq_add_neg, add_comm] using neg_mem (hcf x)

theorem Good.add (hf : q.Good n f) (hg : q.Good n g) : q.Good (n + 1) (f + g) := by
  obtain ⟨c, hc, hcf⟩ := hf
  obtain ⟨d, hd, hdg⟩ := hg
  refine ⟨(fun e => c e + d e), fun e => ?_, ?_⟩
  · rw [pow_succ, mul_two]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (hc e) (hd e))
  · intro x
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, add_sub_add_comm]
    exact add_mem (hcf x) (hdg x)

theorem Good.sub (hf : q.Good n f) (hg : q.Good n g) : q.Good (n + 1) (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-! ## Slot assignments -/

section

variable {B : ℕ}

/-- Window slots assigning chunks to low and pad respectively. -/
private def slots (r : ℕ) (l p : Multiset (Fin B)) : Multiset (Letter B) :=
  Multiset.replicate r Letter.bit + (l.map Letter.low + p.map Letter.pad)

variable (r : ℕ) (l p : Multiset (Fin B)) (i : Fin B)

private theorem card_slots : (slots r l p).card = r + (l.card + p.card) := by
  simp [slots]

private theorem slots_scaled : ((slots r l p).map Letter.scaled).sum = l.card + p.card := by
  simp [slots, Function.comp_def, Multiset.map_const']

private theorem slots_cost : ((slots r l p).map Letter.cost).sum = l.card := by
  simp [slots, Function.comp_def, Multiset.map_const']

private theorem count_le_slots : l.count i ≤ (slots r l p).count (.low i) := by
  have hinj : Function.Injective (@Letter.low B) := fun _ _ => Letter.low.inj
  rw [slots, Multiset.count_add, Multiset.count_add, Multiset.count_map_eq_count' _ _ hinj]
  exact (Nat.le_add_right ..).trans (Nat.le_add_left ..)

private theorem slots_bit : slots (r + 1) l p = .bit ::ₘ slots r l p := by
  simp [slots, Multiset.replicate_succ]

private theorem slots_low : slots r (i ::ₘ l) p = .low i ::ₘ slots r l p := by
  simp [slots]

private theorem slots_pad : slots r l (i ::ₘ p) = .pad i ::ₘ slots r l p := by
  simp [slots]

end

variable (q)

/-- Assign `2*m` slots to every chunk. -/
private def batch : Multiset (Fin q.B) := (2 * q.m) • Finset.univ.val

omit [Fintype C] [DecidableEq C] in
private theorem card_batch : q.batch.card = q.d := by
  simp [batch, d, Multiset.card_nsmul]

omit [Fintype C] [DecidableEq C] in
private theorem count_batch (i : Fin q.B) : q.batch.count i = 2 * q.m := by
  simp [batch, Multiset.count_nsmul, Multiset.count_eq_of_nodup (Finset.nodup _)]

/-- Optional extra bit. -/
def tailBit (extra : Bool) : q.Family :=
  fun x => if extra then x.T .bit else 1

/-- The basic expression with a window coefficient. -/
private def block (s : Multiset (Letter q.B)) (j : ℕ) (extra : Bool) : q.Family :=
  fun x =>
    coeff s (window q.t q.a q.b x.T) *
    coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) *
    q.tailBit extra x

private theorem block_bit (s : Multiset (Letter q.B)) (j : ℕ) (extra : Bool) (i : Fin q.B) :
    q.block (.bit ::ₘ s) j extra =
      q.block (.low i ::ₘ s) j extra - q.block (.pad i ::ₘ s) j extra := by
  funext x
  obtain ⟨_, h⟩ := window_multilinear q.t q.a q.b x.comm s
  rw [Pi.sub_apply, block, block, block, h, h, h, ← sub_mul, ← sub_mul,
    ← map_sub, x.data.low_sub_pad]

private theorem block_assigned (r j : ℕ) (extra : Bool) (hdeg : r + q.d + j + 1 ≤ 2 * q.k)
    (l p : Multiset (Fin q.B)) (h : l + p = q.batch) :
    q.Good 0 (q.block (slots r l p) j extra) := by
  have hcard : l.card + p.card = q.d := by rw [← Multiset.card_add, h, card_batch]
  by_cases hp : q.m ≤ p.card
  · -- Correction case. We can mark a pad, and low cost is at most d - m.
    obtain ⟨i, hi⟩ := Multiset.card_pos_iff_exists_mem.mp (q.hm.trans_le hp)
    obtain ⟨p, rfl⟩ := Multiset.exists_cons_of_mem hi
    apply good_of_term ⟨slots r l p, i, j, extra⟩
    · rw [Multiset.card_cons] at hp hcard
      constructor
      · rw [card_slots, Nat.add_assoc r, Nat.add_assoc l.card, hcard]
        exact hdeg
      · rw [slots_scaled, Nat.add_assoc]
        exact hcard
      · rw [slots_cost]
        change l.card ≤ q.d - q.m
        omega
    · intro x
      rw [block, slots_pad, Term.eval, insertWindow_eq q.t x.comm _ q.hab]
      rfl
  · -- Kept terms have many lows for every chunk, so have full credit.
    have hlow (i) : q.m ≤ (slots r l p).count (.low i) := by
      apply le_trans _ (count_le_slots ..)
      have he := count_batch q i
      rw [← h, Multiset.count_add] at he
      have := p.count_le_card i
      omega
    apply good_of_err
    intro x
    have hlo := full_credit x.data q.hab (hlow _)
    rw [card_slots, hcard] at hlo
    have hfast :
        coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) ∈ x.p.grade j 0 := by
      have hf := scored_fast q.t q.b (test_scored x.data) (Multiset.replicate j .bit)
      simpa [pathGrade] using hf
    have htail : q.tailBit extra x ∈ x.p.grade 1 0 := by
      rw [tailBit]
      split
      · exact x.data.letter_mem _
      · exact x.p.mono (Nat.zero_le _) le_rfl x.p.one_mem
    exact AddSubgroup.mem_sup_left
      (x.p.mono hdeg le_rfl (x.p.mul_mem (x.p.mul_mem hlo hfast) htail))

private theorem assign (r j : ℕ) (extra : Bool) (hdeg : r + q.d + j + 1 ≤ 2 * q.k)
    (todo l p : Multiset (Fin q.B)) (h : todo + (l + p) = q.batch) :
    q.Good todo.card (q.block (slots (r + todo.card) l p) j extra) := by
  induction todo using Multiset.induction_on generalizing l p with
  | empty =>
    rw [zero_add] at h
    rw [Multiset.card_zero, Nat.add_zero]
    exact block_assigned q r j extra hdeg l p h
  | cons i todo ih =>
    rw [Multiset.card_cons, ← Nat.add_assoc, slots_bit, block_bit q _ _ _ i,
      ← slots_low, ← slots_pad]
    rw [Multiset.cons_add] at h
    apply Good.sub <;> apply ih <;> simpa using h

private theorem block_high (i j : ℕ) (extra : Bool)
    (h : q.k ≤ i + j) (hdeg : i + j + 1 ≤ 2 * q.k) :
    q.Good q.d (q.block (Multiset.replicate i .bit) j extra) := by
  by_cases hi : q.d ≤ i
  · -- Enough window slots for all the assignments.
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi
    simpa [slots, card_batch] using assign q r j extra hdeg q.batch 0 0 (by simp)
  · -- Too many slots above speed b, so this term vanishes.
    rw [q.k_eq] at h
    have hj : q.d < j := by omega
    apply good_of_err
    intro x
    have hz : coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) = 0 := by
      have hs : coeff (Multiset.replicate j .bit) (fast q.t q.b x.T) ∈ slope .fast q.t q.b j := by
        simpa using onSide_fast q.t q.b x.T (Multiset.replicate j .bit)
      ext u v
      rw [Matrix.zero_apply]
      by_contra hne
      have hle : (j : ℝ) * q.b ≤ q.t u - q.t v :=
        allows_of_mem_slope hs (by omega) hne
      have hlt : q.t u - q.t v < (j : ℝ) * q.b :=
        (q.span u v).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le)
          (q.ha.le.trans q.hab))
      exact hlt.not_ge hle
    rw [block, hz, mul_zero, zero_mul]
    exact zero_mem _

/-! ## Representability of the fast coefficients -/

/-- Split slots in the identity `U_a = W * U_b` (`U` denotes `fast`).
Assign `i` to the window, `j` to `U_b`, with `n` more slots. -/
private theorem split_fast (extra : Bool) (i j n : ℕ)
    (h : q.k ≤ i + j + n) (hdeg : i + j + n < 2 * q.k) :
    q.Good (q.d + n) fun x =>
      coeff (Multiset.replicate n .bit)
        ((D .bit)^[i] (window q.t q.a q.b x.T) * (D .bit)^[j] (fast q.t q.b x.T)) *
      q.tailBit extra x := by
  induction n generalizing i j with
  | zero =>
    simp only [Multiset.replicate_zero, coeff_mul_empty, coeff_empty_iterate_D]
    exact block_high q i j extra h hdeg
  | succ n ih =>
    apply ((ih (i + 1) j (by omega) (by omega)).add (ih i (j + 1) (by omega) (by omega))).congr
    intro x
    rw [Multiset.replicate_succ, ← coeff_D, D_mul, map_add, add_mul, Pi.add_apply,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- Fast coefficients of relevant degrees can be represented by the correction terms,
with or without a trailing bit. -/
theorem good_fast (extra : Bool) (n : ℕ) (h : q.k ≤ n) (hdeg : n < 2 * q.k) :
    q.Good (3 * q.k) fun x =>
      coeff (Multiset.replicate n .bit) (fast q.t q.a x.T) * q.tailBit extra x := by
  have hcost : q.d + n ≤ 3 * q.k := by have := q.k_eq; omega
  simpa [window_mul_fast] using (split_fast q extra 0 0 n (by omega) (by omega)).mono hcost

end Problem

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
