module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet.Parts
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Source
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet

/-!
# Rebate from contacts

In the height saving for disjoint intervals we slightly under-count the
incidence: count only primes where the **entire** short piece sees an
immediate predecessor. Only a bounded additional error in the prime
estimate. This also avoids interchanging the prime sum and an integral.

The pieces need not have exactly equal widths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet

open Classical Real Digit Filter Finset

variable {ι κ E : Type} [Fintype κ] (S : Sheet ι κ)

/-- Credit per unit exponential length if there is coverage in the
given color at all points of the short piece shifted back by log p. -/
def credit (a z : ℝ) (p : Nat.Primes) (j : ι) : ℝ :=
  if ∀ r ∈ Set.Ioc a z, 0 < S.count (r - logP p.val) j then gold p else 0

lemma credit_nonneg (a z : ℝ) (p : Nat.Primes) (j : ι) :
    0 ≤ S.credit a z p j := by
  rw [credit]; split
  · exact (gold_pos _).le
  · exact le_rfl

variable [Field E] [NumberField E] [IsGalois ℚ E]

local notation "d" => (Fintype.card Gal(E/ℚ) : ℝ)

/-- For any short piece we can get (up to C*(1+B-z)) the full
mass in each color, in the chosen Frobenius class. -/
def Credits (ι κ E : Type) [Fintype κ] [Field E] [NumberField E] [IsGalois ℚ E]
    (P : Nat.Primes → Prop) (C : ℝ) : Prop :=
  ∀ (S : Sheet ι κ) {a z B : ℝ}, S.Plain → (∀ i, S.hi i ≤ B) → Short a z → z ≤ B →
    ∃ ps : Finset Nat.Primes, (∀ p ∈ ps, P p) ∧
      ∀ (j : ι) (g : Gal(E/ℚ)),
        (S.mass j - C * (1+B-z)) / Fintype.card Gal(E/ℚ) ≤
          ∑ p ∈ ps, S.credit a z p j * share E g p

lemma credits (ι κ E : Type) [Fintype κ] [Field E] [NumberField E]
    [IsGalois ℚ E] [Source E] {P : Nat.Primes → Prop} (hp : ∀ᶠ p in cofinite, P p) :
    ∃ C ≥ 0, Credits ι κ E P C := by
  obtain ⟨c,hc,h⟩ := Source.always E hp
  have c0 : 0 ≤ c := by linarith
  refine ⟨Fintype.card κ * (c+1), by positivity, fun S a z B hS hb short hz => ?_⟩
  choose ps mem paid using fun i => h (B - S.hi i) (a - S.lo i) (sub_nonneg.mpr (hb i))
  refine ⟨univ.biUnion ps, ?_, fun j g => ?_⟩
  · intro p hp'
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp'
    exact (mem i p hi).1
  let q (i : κ) := if S.color i = j then ps i else ∅
  have sub (i p) (hp : p ∈ q i) : S.color i = j ∧ p ∈ ps i := by
    by_cases e : S.color i = j
    · simpa [q,e] using hp
    · simp [q,e] at hp
  have band (i p) (hp : p ∈ q i) (r) (hr : r ∈ Set.Ioc a z) :
      r - logP p.val ∈ S.band i := by
    obtain ⟨-,hl,hu⟩ := mem i p (sub i p hp).2
    obtain ⟨_,_⟩ := hr
    constructor <;> linarith
  have disj : (↑(univ : Finset κ) : Set κ).PairwiseDisjoint q := by
    intro i _ k _ ne
    exact disjoint_left.mpr fun {p} hi hk => ne <| hS.unique
      (band _ _ hi z ⟨short.1,le_rfl⟩)
      (band _ _ hk z ⟨short.1,le_rfl⟩)
      ((sub _ _ hi).1.trans (sub _ _ hk).1.symm)
  refine le_trans (b := ∑ p ∈ univ.biUnion q, S.credit a z p j * share E g p) ?_
    (sum_le_sum_of_subset_of_nonneg (biUnion_mono fun i _ p hp => (sub i p hp).2)
      (fun p _ _ => mul_nonneg (credit_nonneg ..) (share_nonneg ..)))
  rw [mass, mul_assoc, ← nsmul_eq_mul, ← card_univ, ← sum_const,
    ← sum_sub_distrib, sum_div, sum_biUnion disj]
  refine sum_le_sum fun i _ => ?_
  have nn : 0 ≤ ∑ p ∈ q i, S.credit a z p j * share E g p :=
    sum_nonneg fun _ _ => mul_nonneg (credit_nonneg ..) (share_nonneg ..)
  have trivial :
      (0 - (c+1) * (1+B-z)) / Fintype.card Gal(E/ℚ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (mul_nonneg (by positivity) (by linarith)))
      (by positivity)
  split
  case isFalse => exact trivial.trans nn
  next e =>
    rw [len]
    rcases max_choice (S.hi i - S.lo i) 0 with pos|empty
    · rw [pos]
      refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) ((paid i g).trans ?_)
      · nlinarith [short.2]
      apply le_of_eq
      refine sum_congr (by simp [q,e]) fun p hp => ?_
      rw [credit, ite_eq_left (fun r hr => (S.count_pos ..).mpr ⟨i,e,band i p hp r hr⟩)]
    · rw [empty]
      exact trivial.trans nn

/-- Rebate for a piece with immediate predecessors across its width. -/
def rebate (p : Nat.Primes) (θ : Equiv.Perm ι) (i : κ) : ℝ :=
  (exp (S.hi i) - exp (S.lo i)) * S.credit (S.lo i) (S.hi i) p (θ (S.color i))

/-- Total rebate. Used for sheets of short pieces. -/
def refund (p : Nat.Primes) (θ : Equiv.Perm ι) : ℝ := ∑ i, S.rebate p θ i

variable [Fintype ι] [DecidableEq ι] (L : Lines ι E) {C : ℝ} {P : Nat.Primes → Prop}

lemma Credits.recover (h : Credits ι κ E P C) (hC : 0 ≤ C) (hS : S.Plain)
    {B : ℝ} (hb : ∀ i, S.hi i ≤ B)
    {κ' : Type} [Fintype κ'] (T : Sheet ι κ') (e : S.count = T.count)
    (short : ∀ i, Short (T.lo i) (T.hi i)) (hb' : ∀ i, T.hi i ≤ B) :
    ∃ ps : Finset Nat.Primes, (∀ p ∈ ps, P p) ∧
      ∑ i, L.avg S.mass (T.color i) * (exp (T.hi i) - exp (T.lo i)) ≤
        (∑ p ∈ ps, (∑ v : AbovePrime E p, T.refund p (L.perm (v.val.arFrob ℚ))) /
          Fintype.card (AbovePrime E p)) + C * ∑ i, edge B (T.hi i) := by
  choose pays mem paid using fun i => h S hS hb (short i) (hb' i)
  let ps := univ.biUnion pays
  refine ⟨ps, ?_, ?_⟩
  · intro p hp; obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp; exact mem i p hi
  let back (p : Nat.Primes) (i : κ') :=
    ∑ g, T.rebate p (L.perm g) i * share E g p
  have eq (p : Nat.Primes) : (∑ v : AbovePrime E p,
        T.refund p (L.perm (v.val.arFrob ℚ))) / Fintype.card (AbovePrime E p)
      = ∑ i, back p i := by
    rw [← sum_share E (fun g => T.refund p (L.perm g))]
    simp only [refund, sum_mul]
    exact sum_comm
  simp_rw [eq]
  rw [sum_comm (f := back), mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  let w := exp (T.hi i) - exp (T.lo i)
  have nw : 0 ≤ w := sub_nonneg.mpr (exp_le_exp.mpr (short i).1.le)
  let err := C * (1+B-T.hi i)
  have ne : 0 ≤ err := mul_nonneg hC (by linarith [hb' i])
  let c (g : Gal(E/ℚ)) := L.perm g (T.color i)
  have le (g : Gal(E/ℚ)) :
      (S.mass (c g) - err) / d * w ≤
        ∑ p ∈ ps, T.rebate p (L.perm g) i * share E g p := by
    simp only [rebate, mul_assoc, ← mul_sum]
    rw [mul_comm _ w]
    gcongr
    apply (paid i (c g) g).trans
    have ec : S.credit = T.credit := by unfold credit; rw [e]
    rw [ec]
    exact sum_le_sum_of_subset_of_nonneg (subset_biUnion_of_mem pays (mem_univ i))
      fun _ _ _ => mul_nonneg (credit_nonneg ..) (share_nonneg ..)
  have all := sum_le_sum (s := univ) (fun g _ => le g)
  rw [← sum_mul, ← sum_div, sum_sub_distrib, sub_div, sum_const,
    card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity), sub_mul,
    sub_le_iff_le_add] at all
  apply all.trans
  unfold back
  rw [sum_comm]
  refine add_le_add le_rfl ?_
  rw [edge, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (exp_pos _).le) ne

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Sheet
