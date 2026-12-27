module
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
The simplex estimate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Count
open Finset Real

/-- Volume of the d-simplex of total size x. -/
def vol (d : ℕ) (x : ℝ) : ℝ := x ^ d / d.factorial

lemma vol_nonneg {x : ℝ} (d) (hx : 0 ≤ x) : 0 ≤ vol d x := by unfold vol; positivity

variable {t : ℝ}

/-- Peel one positive dimension, strip by strip. -/
private lemma slices (ht : 0 ≤ t) (d N : ℕ) :
    ∑ j ∈ Icc 1 N, t * vol d (t * (N - j : ℕ)) ≤ vol (d+1) (t * N) := by
  have step (x : ℝ) (hx : 0 ≤ x) :
      t * vol d x ≤ vol (d+1) (x+t) - vol (d+1) x := by
    unfold vol
    rw [Nat.factorial_succ]
    push_cast
    have h := pow_add_mul_le_add_pow (b := t) hx (by positivity) (d+1)
    push_cast at h
    field_simp
    linarith
  suffices h : ∑ k ∈ range N, t * vol d (t * k) ≤ vol (d+1) (t*N) by
    refine le_trans (le_of_eq ?_) h
    refine sum_bij' (fun j _ => N-j) (fun k _ => N-k) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
      simp only [mem_Icc, mem_range] <;> omega
  induction N with
  | zero => simp [vol]
  | succ N ih =>
    rw [sum_range_succ, Nat.cast_succ, mul_add, mul_one]
    linarith [step (t*N) (by positivity)]

variable {ι α β : Type*}

open scoped Classical

/-- Sum over tuples injectively recorded by stamps.
Each leaf either has level zero throughout or has positive layer throughout;
mass per layer ≤ 1 or t respectively. The total-level budget then bounds the sum
of product masses by the d-simplex volume with side t times budget, for d positive leaves.
-/
lemma simplex [DecidableEq ι] (ht : 0 ≤ t)
    (I : Finset ι) (p : Finset ι) (S : Finset α) (N : ℕ)
    (stamp : ι → α → β) (lev : β → ℕ) (wt : ι → β → ℝ)
    (key : ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ I, stamp i x = stamp i y) → x = y)
    (cost : ∀ x ∈ S, ∑ i ∈ I, lev (stamp i x) ≤ N)
    (pos : ∀ x ∈ S, ∀ i ∈ I, lev (stamp i x) ≠ 0 ↔ i ∈ p)
    (nn : ∀ i ∈ I, ∀ b, 0 ≤ wt i b)
    (bound : ∀ i ∈ I, ∀ (k : ℕ) (s : Finset β), (∀ b ∈ s, ∃ x ∈ S, stamp i x = b) →
      (∀ b ∈ s, lev b = k) → ∑ b ∈ s, wt i b ≤ if i ∈ p then t else 1) :
    ∑ x ∈ S, ∏ i ∈ I, wt i (stamp i x) ≤ vol #(I ∩ p) (t * N) := by
  induction I using Finset.induction_on generalizing S N with
  | empty =>
    have h : S.card ≤ 1 := card_le_one.mpr fun x hx y hy => key x hx y hy (by simp)
    simpa [vol] using (Nat.cast_le (α := ℝ)).mpr h
  | @insert i I hi ih =>
    simp only [sum_insert hi] at cost
    let W k := vol #(I ∩ p) (t * (N - k : ℕ))
    have group (b) :
        ∑ x ∈ S with stamp i x = b, ∏ j ∈ insert i I, wt j (stamp j x) ≤
          wt i b * W (lev b) := by
      rw [sum_filter]
      calc
        _ = wt i b * ∑ x ∈ S with stamp i x = b, ∏ j ∈ I, wt j (stamp j x) := by
          rw [mul_sum, sum_filter]
          refine sum_congr rfl fun x _ => ?_
          split
          · rename_i e; rw [prod_insert hi, e]
          · rfl
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (nn i (mem_insert_self ..) b)
          refine ih _ _ ?_ ?_ ?_ (fun j hj => nn j (mem_insert_of_mem hj)) ?_
          · intro x hx y hy f
            exact key x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 fun j hj => by
              rcases mem_insert.mp hj with rfl | hj
              · exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
              · exact f j hj
          · intro x hx
            obtain ⟨hmem, rfl⟩ := mem_filter.mp hx
            specialize cost x hmem
            omega
          · exact fun x hx j hj => pos x (mem_filter.mp hx).1 j (mem_insert_of_mem hj)
          · intro j hj k s hs
            exact bound j (mem_insert_of_mem hj) k s fun c hc =>
              let ⟨x, hx, e⟩ := hs c hc
              ⟨x, (mem_filter.mp hx).1, e⟩
    let A := S.image (stamp i)
    let L := if i ∈ p then Icc 1 N else {0}
    have maps : ∀ b ∈ A, lev b ∈ L := by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
      have := pos x hx i (mem_insert_self ..)
      specialize cost x hx
      by_cases h : i ∈ p <;> simp [h, L] at this ⊢ <;> omega
    rw [← sum_fiberwise_of_maps_to (show ∀ x ∈ S, stamp i x ∈ A from
      fun x hx => mem_image_of_mem _ hx)]
    refine (sum_le_sum fun b _ => group b).trans ?_
    rw [← sum_fiberwise_of_maps_to maps]
    calc
      _ ≤ ∑ k ∈ L, (if i ∈ p then t else 1) * W k := by
        refine sum_le_sum fun k _ => ?_
        rw [show (∑ b ∈ A with lev b = k, wt i b * W (lev b)) =
            (∑ b ∈ A with lev b = k, wt i b) * W k by
          rw [sum_mul]
          exact sum_congr rfl fun _ hb => by rw [(mem_filter.mp hb).2]]
        exact mul_le_mul_of_nonneg_right
          (bound i (mem_insert_self ..) k _
            (fun _ hb => mem_image.mp (mem_filter.mp hb).1)
            (fun _ hb => (mem_filter.mp hb).2))
          (vol_nonneg _ (by positivity))
      _ ≤ _ := by
        by_cases h : i ∈ p
        · rw [insert_inter_of_mem h, card_insert_of_notMem (by simp [hi])]
          simpa [L, h, W] using slices ht #(I ∩ p) N
        · simp [insert_inter_of_notMem h, L, h, W]

/-- The compressed Stirling-type estimate needed when d is close to n. -/
lemma vol_bound {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b)
    (n d : ℕ) (hd : d ≤ n) (hn : n ≤ d + 8) (h : x ≤ 10*n/b) :
    vol d x ≤ (1+b/10)^8 * (10 * exp 1 / b)^n := by
  let a := 10 / b
  have ha : 0 < a := by unfold a; positivity
  have hz : x ≤ a * n := h.trans_eq (by unfold a; ring)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd
  have k8 : k ≤ 8 := by omega
  have adj : a ^ d ≤ (1+b/10)^8 * a^n := by
    rw [hk, pow_add]
    calc
      _ = (b / 10)^k * (a ^ d * a ^ k) := by
        rw [mul_left_comm, ← mul_pow, show b / 10 * a = 1 by unfold a; field_simp]
        simp
      _ ≤ _ := mul_le_mul_of_nonneg_right ((show (b/10)^k ≤ (1+b/10)^k by
          gcongr; linarith).trans <| pow_le_pow_right₀ (by linarith) k8) (by positivity)
  calc
    _ ≤ vol d (a * n) := by unfold vol; gcongr
    _ = a^d * vol d n := by unfold vol; rw [mul_pow, mul_div_assoc]
    _ ≤ ((1+b/10)^8 * a^n) * exp n :=
      mul_le_mul adj (Real.pow_div_factorial_le_exp _ (by positivity) d)
        (vol_nonneg _ (by positivity)) (by positivity)
    _ = _ := by
      rw [show 10 * exp 1 / b = a * exp 1 by unfold a; ring,
        mul_pow, ← exp_nat_mul, mul_one, mul_assoc]

/-- Options for the positive-layer set; allowing at most eight exceptions. -/
def options [DecidableEq ι] (V : Finset ι) : Finset (Finset ι) :=
  (range 9).biUnion fun k => (V.powersetCard k).image fun m => V \ m

lemma mem_options [DecidableEq ι] {s V : Finset ι} (sub : s ⊆ V) (le : #V ≤ #s + 8) :
    s ∈ options V := by
  refine mem_biUnion.mpr ⟨#(V \ s), mem_range.mpr ?_,
    mem_image.mpr ⟨_, mem_powersetCard.mpr ⟨sdiff_subset, rfl⟩,
      Finset.sdiff_sdiff_eq_self sub⟩⟩
  have := card_sdiff_of_subset sub
  omega

lemma card_options [DecidableEq ι] (V : Finset ι) :
    #(options V) ≤ 9 * (#V + 1)^8 := by
  refine card_biUnion_le.trans ?_
  refine (sum_le_card_nsmul _ _ ((#V + 1)^8) (fun i h => ?_)).trans ?_
  · refine card_image_le.trans ?_
    rw [card_powersetCard]
    refine (Nat.choose_le_pow ..).trans ?_
    have : i < 9 := mem_range.mp h
    exact (Nat.pow_le_pow_left (Nat.le_add_right _ 1) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  · simp

/-- Total cost allowance for a slice of states with a fixed `q`. -/
def sliceCost (n : ℕ) (b : ℝ) : ℝ :=
  9 * (n+1)^8 * ((1+b/10)^8 * (10 * exp 1 / b)^n)

/-- Many positive leaves, budget 10n. -/
lemma many [DecidableEq ι] {σ b : ℝ} (hs : 0 < σ) (hb : 0 < b)
    (n : ℕ) (I : Finset ι) (hi : #I ≤ n) (S : Finset α)
    (stamp : ι → α → β) (lev : β → ℕ) (wt : ι → β → ℝ)
    (key : ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ I, stamp i x = stamp i y) → x = y)
    (cost : ∀ x ∈ S, ∑ i ∈ I, (lev (stamp i x) : ℝ)*σ ≤ 10*n)
    (many : ∀ x ∈ S, n ≤ #(I.filter fun i => lev (stamp i x) ≠ 0) + 8)
    (nn : ∀ i ∈ I, ∀ z, 0 ≤ wt i z)
    (bound : ∀ i ∈ I, ∀ (k : ℕ) (s : Finset β), (∀ z ∈ s, ∃ x ∈ S, stamp i x = z) →
      (∀ z ∈ s, lev z = k) → ∑ z ∈ s, wt i z ≤ if k ≠ 0 then σ/b else 1) :
    ∑ x ∈ S, ∏ i ∈ I, wt i (stamp i x) ≤ sliceCost n b := by
  let N := ⌊10*(n:ℝ)/σ⌋₊
  have space : σ/b * N ≤ 10*n/b := by
    have h : (N:ℝ) ≤ 10*n/σ := Nat.floor_le (by positivity)
    rw [div_mul_eq_mul_div, mul_comm]
    gcongr 1
    exact (le_div_iff₀ hs).mp h
  let f x := I.filter fun i => lev (stamp i x) ≠ 0
  let K := (1+b/10)^8 * (10 * exp 1 / b)^n
  rw [← sum_fiberwise_of_maps_to (show ∀ x ∈ S, f x ∈ options I from
    fun x h => mem_options (filter_subset ..) (hi.trans (many x h)))]
  refine (sum_le_card_nsmul _ _ K (fun p _ => ?_)).trans ?_
  · rcases ({x ∈ S | f x = p}).eq_empty_or_nonempty with e | non
    · rw [e, sum_empty]; unfold K; positivity
    have pos : ∀ x ∈ {x ∈ S | f x = p}, ∀ i ∈ I, lev (stamp i x) ≠ 0 ↔ i ∈ p := by
      intro x hx i hi'
      rw [← (mem_filter.mp hx).2]
      simp [f, hi']
    refine (simplex (show 0 ≤ σ/b by positivity) I p _ N stamp lev wt
      (fun x hx y hy => key x (mem_filter.mp hx).1 y (mem_filter.mp hy).1) ?_ pos nn ?_).trans ?_
    · intro x hx
      apply Nat.le_floor
      rw [le_div_iff₀ hs, Nat.cast_sum, sum_mul]
      exact cost x (mem_filter.mp hx).1
    · intro i h k s sub all
      rcases s.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
      · rw [sum_empty]; split <;> positivity
      have e : k ≠ 0 ↔ i ∈ p := by
        obtain ⟨x, hx, e⟩ := sub z hz
        rw [← all z hz, ← e]
        exact pos x hx i h
      simp only [← e]
      exact bound i h k s (fun z hz =>
        let ⟨x, hx, he⟩ := sub z hz
        ⟨x, (mem_filter.mp hx).1, he⟩) all
    · obtain ⟨x, hx⟩ := non
      rw [← (mem_filter.mp hx).2, inter_eq_right.mpr (filter_subset ..)]
      exact vol_bound (by positivity) hb _ _ (card_filter_le .. |>.trans hi)
        (many x (mem_filter.mp hx).1) space
  · rw [nsmul_eq_mul]
    unfold sliceCost
    refine mul_le_mul_of_nonneg_right ?_ (by unfold K; positivity)
    exact_mod_cast (card_options I).trans (by gcongr)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Pocket.Count
