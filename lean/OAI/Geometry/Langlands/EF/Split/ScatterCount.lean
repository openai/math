module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Positivity

/-!
# A finite counting lemma for scattering

Used for the radix splitting argument. Instead of any
probability bounds via binomial coefficients, use a swap switching estimate.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.Geometry.Langlands.EF.Split

namespace Switch

open Finset Equiv

variable {ι : Type} [DecidableEq ι] (X Y : Finset ι)

def hits (σ : Perm ι) : Finset ι := Y.filter fun i => σ i ∈ X

/-- Free to replace a hit by any target by one swap, losing no other hits. -/
theorem lost_le_one (σ : Perm ι) (i z : ι) (hi : σ i ∈ X) :
    #(hits X Y σ) ≤ #(hits X Y (swap (σ i) z * σ)) + 1 := by
  apply le_trans _ (card_insert_le i _)
  apply card_le_card
  intro j hj
  simp only [hits, mem_filter, mem_insert] at *
  by_cases h : j = i
  · exact .inl h
  refine .inr ⟨hj.1, ?_⟩
  rw [Perm.mul_apply, swap_apply_def, ite_eq_right (σ.injective.ne h)]
  split
  · exact hi
  · exact hj.2

variable [Fintype ι]

def tail (k : ℕ) : Finset (Perm ι) := univ.filter fun σ => k ≤ #(hits X Y σ)

set_option backward.isDefEq.respectTransparency.types false in
/-- Count triples bad-permutation, hit, new target by switching. -/
theorem step (k : ℕ) :
    #(tail X Y (k+1)) * (k+1) * Fintype.card ι ≤ #(tail X Y k) * #Y * #X := by
  calc
    _ ≤ #(((tail X Y (k+1)).sigma (hits X Y)) ×ˢ (univ : Finset ι)) := by
      rw [card_product, card_sigma, card_univ]
      apply Nat.mul_le_mul_right
      exact card_nsmul_le_sum (tail X Y (k+1)) (fun σ => #(hits X Y σ)) (k+1)
        fun _ h => (mem_filter.mp h).2
    _ ≤ #((tail X Y k ×ˢ Y) ×ˢ X) := by
      refine card_le_card_of_injOn
        (fun (⟨σ, i⟩, z) => ((swap (σ i) z * σ, i), σ i)) ?_ ?_
      · rintro ⟨⟨σ, i⟩, z⟩ h
        simp only [mem_coe, mem_product, mem_sigma, tail, hits, mem_filter] at h ⊢
        obtain ⟨⟨⟨-, hσ⟩, hi, hi'⟩, -⟩ := h
        exact ⟨⟨⟨mem_univ _, Nat.le_of_succ_le_succ (hσ.trans
          (lost_le_one X Y σ i z hi'))⟩, hi⟩, hi'⟩
      · rintro ⟨⟨σ, i⟩, z⟩ _ ⟨⟨τ, j⟩, w⟩ _ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨⟨hσ, rfl⟩, he⟩ := h
        have hw : z = w := by simpa using DFunLike.congr_fun hσ i
        subst w
        rw [he] at hσ
        rw [mul_left_cancel hσ]
    _ = _ := by rw [card_product, card_product]

variable [Nonempty ι]

/-- Exponential tail starting at twice the mean. -/
theorem bound (k d : ℕ) (h : 2 * #X * #Y ≤ k * Fintype.card ι) :
    #(tail X Y (k+d)) * 2^d ≤ Fintype.card (Perm ι) := by
  induction d with
  | zero => simpa using card_le_univ (tail X Y k)
  | succ d ih =>
    rw [pow_succ', ← mul_assoc, ← Nat.add_assoc]
    refine le_trans (Nat.mul_le_mul_right _ ?_) ih
    apply Nat.le_of_mul_le_mul_right (c := (k+d+1) * Fintype.card ι) _ (by positivity)
    calc
      _ = 2 * (#(tail X Y (k+d+1)) * (k+d+1) * Fintype.card ι) := by ac_rfl
      _ ≤ 2 * (#(tail X Y (k+d)) * #Y * #X) :=
        Nat.mul_le_mul_left _ (step X Y _)
      _ = #(tail X Y (k+d)) * (2 * #X * #Y) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (h.trans (Nat.mul_le_mul_right _ (by omega)))

end Switch

open Finset Equiv Switch

/-- Simultaneously over an arbitrary test family. -/
theorem exists_perm {ι τ : Type} [DecidableEq ι] [Fintype ι] [Nonempty ι] [Fintype τ]
    (X Y : τ → Finset ι) (k : τ → ℕ) (d : ℕ) (hd : Fintype.card τ < 2^d) :
    ∃ σ : Perm ι, ∀ t, 2 * #(X t) * #(Y t) ≤ k t * Fintype.card ι →
      #(hits (X t) (Y t) σ) < k t + d := by
  classical
  let S := univ.filter fun t => 2 * #(X t) * #(Y t) ≤ k t * Fintype.card ι
  let T := fun t => tail (X t) (Y t) (k t + d)
  let B := S.biUnion T
  have h : #B < Fintype.card (Perm ι) := by
    by_contra! h
    have hl : #B * 2^d < #B * 2^d := calc
      _ ≤ (∑ t ∈ S, #(T t)) * 2^d := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ t ∈ S, #(T t) * 2^d := by rw [sum_mul]
      _ ≤ ∑ _t ∈ S, Fintype.card (Perm ι) :=
        sum_le_sum fun t ht => bound (X t) (Y t) _ _ (mem_filter.mp ht).2
      _ = Fintype.card (Perm ι) * #S := by rw [sum_const, smul_eq_mul, mul_comm]
      _ < Fintype.card (Perm ι) * 2^d :=
        Nat.mul_lt_mul_of_pos_left ((card_le_univ S).trans_lt hd) Fintype.card_pos
      _ ≤ _ := Nat.mul_le_mul_right _ h
    exact (lt_irrefl _ hl)
  rw [← card_univ] at h
  obtain ⟨σ, -, hσ⟩ := exists_mem_notMem_of_card_lt_card h
  refine ⟨σ, fun t ht => ?_⟩
  by_contra! hle
  exact hσ (mem_biUnion.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩,
    mem_filter.mpr ⟨mem_univ _, hle⟩⟩)

variable {B m : ℕ}

/-- In each block, the slots form an interval (e.g. after sorting). -/
def IntervalRows (X : Finset (Fin B × Fin m)) : Prop :=
  ∀ (b : Fin B) (i j k : Fin m), i ≤ j → j ≤ k →
    (b,i) ∈ X → (b,k) ∈ X → (b,j) ∈ X

def intervals (f : Fin B → Bool × Fin m × Fin m) : Finset (Fin B × Fin m) :=
  univ.filter fun p => (f p.1).1 = true ∧ (f p.1).2.1 ≤ p.2 ∧ p.2 ≤ (f p.1).2.2

theorem IntervalRows.exists_code [NeZero m] {X : Finset (Fin B × Fin m)}
    (h : IntervalRows X) : ∃ f, intervals f = X := by
  have hb (b : Fin B) : ∃ c : Bool × Fin m × Fin m, ∀ i : Fin m,
      (c.1 = true ∧ c.2.1 ≤ i ∧ i ≤ c.2.2) ↔ (b,i) ∈ X := by
    let S := univ.filter fun i => (b,i) ∈ X
    have hS (i) : i ∈ S ↔ (b,i) ∈ X := by simp [S]
    by_cases hn : S.Nonempty
    · exact ⟨(true, S.min' hn, S.max' hn), fun i => ⟨
        fun hh => h b _ _ _ hh.2.1 hh.2.2
          ((hS _).mp (min'_mem S hn)) ((hS _).mp (max'_mem S hn)),
        fun hi => ⟨rfl, min'_le S i ((hS _).mpr hi), le_max' S i ((hS _).mpr hi)⟩⟩⟩
    · exact ⟨(false,0,0), fun i => ⟨fun hh => (by cases hh.1),
        fun hi => False.elim (hn ⟨i, (hS _).mpr hi⟩)⟩⟩
  choose f hf using hb
  refine ⟨f, ?_⟩
  ext ⟨b,i⟩
  simp [intervals, hf]

/-- Right blocks whose incoming count exceeds `M`. -/
def loaded (σ : Perm (Fin B × Fin m)) (X : Finset (Fin B × Fin m)) (M : ℕ) :
    Finset (Fin B) :=
  univ.filter fun b => M < #{i | σ (b,i) ∈ X}

theorem loaded_hits (σ : Perm (Fin B × Fin m)) (X : Finset (Fin B × Fin m)) (M : ℕ) :
    #(loaded σ X M) * M ≤ #(hits X (loaded σ X M ×ˢ univ) σ) := by
  unfold hits
  rw [card_filter, sum_product, ← smul_eq_mul]
  apply card_nsmul_le_sum
  intro b hb
  rw [← card_filter]
  exact le_of_lt (mem_filter.mp hb).2

/-- Fixed scatter divides label packets fairly among most blocks,
if layout is sorted within blocks and input has not too many packets.
`σ` maps right to left. -/
def Scatter (r M : ℕ) (σ : Perm (Fin B × Fin m)) : Prop :=
  ∀ X : Finset (Fin B × Fin m), IntervalRows X →
    64 * r * #X ≤ B * m → 2 * r ^ 2 * #(loaded σ X M) ≤ B

theorem exists_scatter (u r H : ℕ) (hB : 0 < B)
    (hu : m = 2 ^ u) (hm : m = 4 * r * H)
    (hsize : (u + u + 3) * (2 * r ^ 2) ≤ H) :
    ∃ σ : Perm (Fin B × Fin m), Scatter r (2 * H) σ := by
  have : NeZero B := ⟨hB.ne'⟩
  have : NeZero m := ⟨by rw [hu]; positivity⟩
  let T := (Fin B → Bool × Fin m × Fin m) × Finset (Fin B)
  have hT : Fintype.card T < 2 ^ ((u+u+3) * B) := by
    simp only [T, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_finset, Fintype.card_fin, hu]
    rw [← mul_pow, pow_mul, pow_add, pow_add]
    apply Nat.pow_lt_pow_left _ hB.ne'
    rw [mul_comm 2 (_ * _), mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)
  obtain ⟨σ, hσ⟩ := exists_perm (fun t : T => intervals t.1)
    (fun t => t.2 ×ˢ univ) (fun t => #t.2 * H) _ hT
  refine ⟨σ, fun X hI hX => ?_⟩
  let Y := loaded σ X (2 * H)
  have h : #(hits X (Y ×ˢ univ) σ) < #Y * H + (u+u+3) * B := by
    obtain ⟨f, hf⟩ := hI.exists_code
    subst X
    apply hσ (f, Y)
    simp only [card_product, card_univ, Fintype.card_prod, Fintype.card_fin]
    calc
      _ = #Y * H * ((2 * 4) * r * #(intervals f)) := by
        conv_lhs => rhs; rhs; rw [hm]
        ac_rfl
      _ ≤ #Y * H * (64 * r * #(intervals f)) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
      _ ≤ _ := Nat.mul_le_mul_left _ hX
  have hl := (loaded_hits σ X _).trans_lt h
  change #Y * _ < _ at hl
  rw [two_mul, mul_add, add_lt_add_iff_left] at hl
  apply Nat.le_of_mul_le_mul_left (c := u+u+3) _ (by omega)
  calc
    _ = #Y * ((u+u+3) * (2 * r ^ 2)) := by dsimp [Y]; ac_rfl
    _ ≤ #Y * H := Nat.mul_le_mul_left _ hsize
    _ ≤ _ := hl.le

theorem Scatter.many {r M : ℕ} (hr : 0 < r)
    {σ : Perm (Fin B × Fin m)} (hσ : Scatter r M σ)
    {τ : Type} [Fintype τ] (hτ : Fintype.card τ = r)
    (X : τ → Finset (Fin B × Fin m))
    (hI : ∀ t, IntervalRows (X t))
    (hX : ∀ t, 64 * r * #(X t) ≤ B * m) :
    2 * r * #(univ.biUnion fun t => loaded σ (X t) M) ≤ B := by
  apply Nat.le_of_mul_le_mul_left _ hr
  rw [← mul_assoc, show r * (2 * r) = 2 * r^2 from by rw [sq]; ac_rfl]
  apply le_trans (Nat.mul_le_mul_left _ card_biUnion_le)
  rw [mul_sum]
  apply le_trans (sum_le_sum fun t _ => hσ (X t) (hI t) (hX t))
  simp [hτ]

end OAI.Geometry.Langlands.EF.Split
