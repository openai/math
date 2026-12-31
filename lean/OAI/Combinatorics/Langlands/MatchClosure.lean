module

public import OAI.Combinatorics.Langlands.DigitLoss
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Combinatorics.Hall.Finite

/-!
# Sparse correction to a bijection (`SparseMatching`)

First smooth multiplicities by short list of shifts. Then expand neighborhoods
using a short generating set of short Cayley diameter. Apply Hall marriage theorem.
-/

/-!
Short list of shifts making a density uniformly close to constant.
-/

namespace OAI.Combinatorics.Langlands.Matching
open Finset Real
open scoped BigOperators

variable {W I : Type} [Fintype W] [Fintype I]

theorem potential [Nonempty W] (g : I → W → ℝ)
    (h : ∀ i, 𝔼 w, exp (g i w) ≤ 1) (k : ℕ) :
    ∃ u : Fin k → W, ∑ i, exp (∑ j, g i (u j)) ≤ Fintype.card I := by
  induction k with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ k ih =>
    obtain ⟨u, hu⟩ := ih
    have : 𝔼 w, ∑ i, exp (g i w + ∑ j, g i (u j)) ≤ Fintype.card I := by
      rw [expect_sum_comm]
      apply le_trans _ hu
      apply sum_le_sum
      intro i _
      simp only [exp_add]
      rw [← expect_mul]
      exact mul_le_of_le_one_left (exp_pos _).le (h i)
    obtain ⟨w, -, hw⟩ := exists_le_of_expect_le univ_nonempty this
    exact ⟨Fin.cons w u, by simpa [Fin.sum_univ_succ]⟩

theorem samples [Nonempty W] (f : I → W → ℝ) {s : ℝ} (hs : s ≤ 1)
    (hf : ∀ i w, |f i w| ≤ s) (hf0 : ∀ i, 𝔼 w, f i w = 0)
    {k : ℕ} (hk : 0 < k) (h : log (Fintype.card I) ≤ k * s ^ 2) :
    ∃ u : Fin k → W, ∀ i, 𝔼 j, f i (u j) ≤ 2 * s ^ 2 := by
  have mgf i : 𝔼 w, exp (f i w - s ^ 2) ≤ 1 := by
    simp only [exp_sub]
    rw [← expect_div, div_le_one (exp_pos _)]
    calc
      _ ≤ 𝔼 w, (f i w + (s ^ 2 + 1)) := by
        apply expect_le_expect
        intro w _
        have hx := (abs_le.mp (abs_exp_sub_one_sub_id_le ((hf i w).trans hs))).2
        have hx' := pow_le_pow_left₀ (abs_nonneg _) (hf i w) 2
        rw [sq_abs] at hx'
        linarith
      _ ≤ _ := by
        rw [expect_add_distrib, hf0, Fintype.expect_const, zero_add]
        exact add_one_le_exp _
  obtain ⟨u, hu⟩ := potential _ mgf k
  refine ⟨u, fun i => ?_⟩
  have h1 : exp (∑ j, (f i (u j) - s ^ 2)) ≤ Fintype.card I :=
    by
      apply le_trans _ hu
      exact single_le_sum (f := fun i => exp (∑ j, (f i (u j) - s ^ 2)))
        (fun _ _ => (exp_pos _).le) (mem_univ i)
  have h2 := log_le_log (exp_pos _) h1
  rw [log_exp, sum_sub_distrib, sum_const, card_univ, ← Fintype.card_mul_expect,
    Fintype.card_fin, nsmul_eq_mul] at h2
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < k from Nat.cast_pos.mpr hk)
  linarith

theorem samples_abs [Nonempty W] (f : I → W → ℝ) {s : ℝ} (hs : s ≤ 1)
    (hf : ∀ i w, |f i w| ≤ s) (hf0 : ∀ i, 𝔼 w, f i w = 0)
    {k : ℕ} (hk : 0 < k) (h : log (Fintype.card I * (2:ℝ)) ≤ k * s ^ 2) :
    ∃ u : Fin k → W, ∀ i, |𝔼 j, f i (u j)| ≤ 2 * s ^ 2 := by
  obtain ⟨u, hu⟩ := samples (fun i : I × Bool => fun w => if i.2 then f i.1 w else -f i.1 w)
    hs (by rintro ⟨i,_|_⟩ <;> simp [hf]) (by rintro ⟨i,_|_⟩ <;> simp [expect_neg_distrib, hf0])
    hk (by simpa)
  refine ⟨u, fun i => abs_le.mpr ⟨?_, hu (i,true)⟩⟩
  simpa [expect_neg_distrib] using neg_le_neg (hu (i,false))

variable [AddCommGroup W]

theorem smooth_aux (v : W → ℝ) {B L : ℝ} (hB : 1 ≤ B) (hL : 1 ≤ L)
    (hv : ∀ x, |v x - 1| ≤ B) (hv1 : 𝔼 x, v x = 1)
    {k : ℕ} (hk : 0 < k)
    (h : log (Fintype.card W * (2:ℝ)) ≤ k * (1 / (32 * L * B)) ^ 2) :
    ∃ u : Fin k → W, ∀ y, |(𝔼 j, v (y - u j)) - 1| ≤ 1 / (16 * L) := by
  have : NeZero k := ⟨hk.ne'⟩
  let t := 1 / (32 * L * B ^ 2)
  let s := 1 / (32 * L * B)
  have ht : 0 < t := by unfold t; positivity
  have hst : t * B = s := by unfold t s; field_simp
  have hs : s ≤ 1 := by
    unfold s
    rw [div_le_one (by positivity)]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hL) hB
  obtain ⟨u, hu⟩ := samples_abs (fun y w => t * (v (y - w) - 1)) hs (by
    intro y w
    rw [abs_mul, abs_of_pos ht, ← hst]
    exact mul_le_mul_of_nonneg_left (hv _) ht.le) (by
      intro y
      have : 𝔼 w, v (y - w) = 𝔼 x, v x := Fintype.expect_equiv (Equiv.subLeft y) _ _ (fun _ => rfl)
      rw [← mul_expect, expect_sub_distrib, Fintype.expect_const, this, hv1, sub_self, mul_zero])
    hk h
  refine ⟨u, fun y => ?_⟩
  have hu' := hu y
  rw [← mul_expect, expect_sub_distrib, Fintype.expect_const, abs_mul, abs_of_pos ht] at hu'
  have : t * (1 / (16 * L)) = 2 * s ^ 2 := by unfold t s; field_simp; ring
  exact le_of_mul_le_mul_left (hu'.trans this.ge) ht

theorem smooth (v : W → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hv : ∀ x, |v x - 1| ≤ exp c) (hv1 : 𝔼 x, v x = 1) :
    ∃ (k : ℕ) (u : Fin k → W), 0 < k ∧ log k ≤ 100 * (matchLoss W + c) ∧
      ∀ y, |(𝔼 j, v (y - u j)) - 1| ≤ 1 / (16 * (1 + log (Nat.card W))) := by
  let L := 1 + log (Nat.card W)
  have hL : 1 ≤ L := le_add_of_nonneg_right (log_nat_nonneg _)
  have hc' : 1 ≤ exp c := one_le_exp hc
  let a := 32 * L * exp c
  have ha : 1 ≤ a :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hL) hc'
  let k := ⌈L * a ^ 2⌉₊
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨u, hu⟩ := smooth_aux v hc' hL hv hv1 hk (by
    have : 0 < Nat.card W := Nat.card_pos
    rw [← Nat.card_eq_fintype_card, log_mul (by positivity) (by norm_num)]
    calc
      _ ≤ L := by
        unfold L
        linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
      _ ≤ k * (1 / a) ^ 2 := by
        rw [div_pow, one_pow, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
        exact Nat.le_ceil _)
  refine ⟨k, u, hk, ?_, hu⟩
  have h0 : 1 ≤ L * a ^ 2 := one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ ha)
  have hk' : (k : ℝ) ≤ 2 * (L * a ^ 2) := by
    unfold k
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans h0)]
  apply (log_le_log (by positivity) hk').trans
  change _ ≤ 100 * (1 + log L + c)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow]
  unfold a
  rw [log_mul (by positivity) (by positivity), log_exp,
    log_mul (by positivity) (by positivity)]
  push_cast
  linarith [log_nonneg hL, log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num),
    log_le_sub_one_of_pos (show (0:ℝ) < 32 by norm_num)]

end OAI.Combinatorics.Langlands.Matching

/-!
Absorption via short generating set.
-/

namespace OAI.Combinatorics.Langlands.Matching
open Finset Real
open scoped BigOperators

variable {W : Type} [AddCommGroup W]

theorem generators [Fintype W] :
    ∃ G : Finset W, 0 ∈ G ∧ (G.card : ℝ) ≤ 2 * (1 + log (Nat.card W)) ∧
      ∀ (f : W → ℝ) (b : ℝ), 0 ≤ b → (∀ g ∈ G, ∀ x, |f (x + g) - f x| ≤ b) →
        ∀ y, f 0 - f y ≤ 4 * (1 + log (Nat.card W)) * b := by
  classical
  let P (k : ℕ) := ∃ G U : Finset W, 0 ∈ G ∧ G.card ≤ k+1 ∧ U.card = 2^k ∧
    ∀ (f : W → ℝ) (b : ℝ), 0 ≤ b → (∀ g ∈ G, ∀ x, |f (x + g) - f x| ≤ b) →
      ∀ u ∈ U, ∀ x, |f (x + u) - f x| ≤ k * b
  have h0 : P 0 := by
    refine ⟨{0}, {0}, by simp, by simp, by simp, ?_⟩
    simp
  let k := Nat.findGreatest P (Nat.card W)
  obtain ⟨G, U, hG0, hG, hU, h⟩ : P k := Nat.findGreatest_spec (Nat.zero_le _) h0
  have hk : 2 ^ k ≤ Nat.card W := by rw [← hU, Nat.card_eq_fintype_card]; exact U.card_le_univ
  have hnext : ¬ P (k+1) := fun hp =>
    Nat.not_succ_le_self k (Nat.le_findGreatest (Nat.lt_two_pow_self.trans_le hk) hp)
  have hex (y : W) : ∃ u ∈ U, u + y ∈ U := by
    by_contra! hy
    let V := U.map (Equiv.addRight y).toEmbedding
    have hd : Disjoint U V := by
      apply disjoint_left.mpr
      intro v hv hv'
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hv'
      exact hy u hu hv
    apply hnext
    refine ⟨insert y G, U ∪ V, mem_insert_of_mem hG0,
      (card_insert_le ..).trans (by omega), ?_, ?_⟩
    · rw [card_union_of_disjoint hd, card_map, hU, pow_succ, mul_two]
    · intro f b hb hf u hu x
      have hf' := h f b hb (fun g hg => hf _ (mem_insert_of_mem hg))
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rcases mem_union.mp hu with hu|hu
      · exact (hf' _ hu x).trans (le_add_of_nonneg_right hb)
      · obtain ⟨v,hv,rfl⟩ := mem_map.mp hu
        change |f (x + (v + y)) - f x| ≤ _
        rw [← add_assoc, add_comm (_ * b)]
        exact (abs_sub_le _ (f (x+v)) _).trans
          (add_le_add (hf _ (mem_insert_self _ _) _) (hf' _ hv x))
  have hk' : (k:ℝ) ≤ 2 * log (Nat.card W) := by
    have hlog := log_nat_mono hk
    rw [Nat.cast_pow, log_pow, Nat.cast_ofNat] at hlog
    linarith [mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num))
      (Nat.cast_nonneg k)]
  refine ⟨G, hG0, ?_, ?_⟩
  · have : (G.card : ℝ) ≤ k+1 := by exact_mod_cast hG
    linarith
  · intro f b hb hf y
    obtain ⟨u, hu, huy⟩ := hex y
    have h1 := (abs_le.mp (h _ _ hb hf _ hu y)).2
    have h2 := (abs_le.mp (h _ _ hb hf _ huy 0)).1
    rw [zero_add, add_comm u] at h2
    linarith [mul_le_mul_of_nonneg_right hk' hb]

theorem gradient (w : W → ℝ) {ε : ℝ} (h : ∀ x, |w x| ≤ ε)
    {A B : Finset W} (hA : A ⊆ B) {g : W} (hg : ∀ y ∈ A, y + g ∈ B)
    (x : W) :
    |(∑ y ∈ A, w (x + g + y)) - ∑ y ∈ A, w (x + y)| ≤ (B.card - (A.card:ℝ)) * (2 * ε) := by
  classical
  have bound (C : Finset W) (hC : C ⊆ B) (hc : C.card = A.card) :
      |(∑ y ∈ B, w (x+y)) - ∑ y ∈ C, w (x+y)| ≤ (B.card - (A.card:ℝ)) * ε := by
    rw [← sum_sdiff hC, add_sub_cancel_right]
    calc
      _ ≤ ∑ y ∈ B \ C, |w (x+y)| := abs_sum_le_sum_abs ..
      _ ≤ ∑ _y ∈ B \ C, ε := sum_le_sum (fun _ _ => h _)
      _ = _ := by
        rw [sum_const, card_sdiff_of_subset hC, nsmul_eq_mul,
          Nat.cast_sub (card_le_card hC), hc]
  let C := A.map (Equiv.addLeft g).toEmbedding
  have hc : C ⊆ B := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
    change g + y ∈ B
    rw [add_comm]
    exact hg y hy
  have hc' := bound C hc (card_map _)
  simp only [C, sum_map, Equiv.coe_toEmbedding, Equiv.coe_addLeft, ← add_assoc] at hc'
  rw [abs_sub_comm] at hc'
  grw [abs_sub_le _ (∑ y ∈ B, w (x+y)), hc', bound A hA rfl]
  apply le_of_eq; ring

/-- Expansion absorbs small errors in density. -/
theorem absorb [Fintype W] (v : W → ℝ) (hv : 𝔼 x, v x = 1)
    (h : ∀ x, |v x - 1| ≤ 1 / (16 * (1 + log (Nat.card W)))) :
    ∃ G : Finset W, logSize (G : Set W) ≤ matchLoss W ∧
      ∀ A B : Finset W, (∀ g ∈ G, ∀ y ∈ A, y + g ∈ B) → ∑ y ∈ A, v y ≤ B.card := by
  obtain ⟨G,h0,hG,hG'⟩ := generators (W := W)
  let L := 1 + log (Nat.card W)
  have hL : 1 ≤ L := le_add_of_nonneg_right (log_nat_nonneg _)
  refine ⟨G, ?_, ?_⟩
  · have hpos : 0 < G.card := card_pos.mpr ⟨_,h0⟩
    rw [logSize, Set.ncard_coe_finset]
    apply (log_le_log (by positivity) hG).trans
    change log (2 * L) ≤ 1 + log L
    rw [log_mul (by norm_num) (by positivity)]
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  intro A B hab
  have hab' : A ⊆ B := fun y hy => by simpa using hab _ h0 y hy
  let f x := ∑ y ∈ A, (v (x+y)-1)
  have hz : 𝔼 x, f x = 0 := by
    unfold f
    rw [expect_sum_comm]
    apply sum_eq_zero
    intro y _
    have : 𝔼 x, v (x+y) = 𝔼 x, v x := Fintype.expect_equiv (Equiv.addRight y) _ _ (fun _ => rfl)
    rw [expect_sub_distrib, Fintype.expect_const, this, hv, sub_self]
  obtain ⟨y, -, hy⟩ := exists_le_of_expect_le univ_nonempty hz.le
  let δ : ℝ := B.card - (A.card:ℝ)
  have hδ : 0 ≤ δ := sub_nonneg.mpr (by exact_mod_cast card_le_card hab')
  have hd : f 0 - f y ≤ δ := by
    calc
      _ ≤ 4 * L * (δ * (2 * (1/(16 * L)))) :=
        hG' f (δ * _) (by positivity)
          (fun g hg => gradient (fun x => v x - 1) h hab' (hab g hg)) y
      _ = δ / 2 := by field_simp; ring
      _ ≤ δ := by linarith
  have : f 0 ≤ δ := by linarith
  simpa [f, sum_sub_distrib, δ] using this

end OAI.Combinatorics.Langlands.Matching

namespace OAI.Combinatorics.Langlands
open Finset Real Matching
open scoped BigOperators Pointwise

variable {Ω W : Type} [Fintype Ω] [AddCommGroup W] [Fintype W]

variable [DecidableEq W]

private noncomputable def mult (f : Ω → W) (y : W) : ℝ := #{x | f x = y}

private theorem mean (f : Ω → W) (hn : Nat.card Ω = Nat.card W) :
    𝔼 y, mult f y = 1 := by
  have : 0 < Fintype.card W := Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card, div_eq_one_iff_eq (by positivity)]
  unfold mult
  rw [← Nat.cast_sum, sum_card_fiberwise_eq_card_filter]
  simpa [Nat.card_eq_fintype_card] using hn

omit [Fintype W] in
private theorem covers (f : Ω → W) (s : Finset Ω) (A : Finset W) (u : W)
    (h : ∀ x ∈ s, f x + u ∈ A) :
    s.card ≤ ∑ y ∈ A, mult f (y - u) := by
  unfold mult
  simp only [eq_sub_iff_add_eq, ← Nat.cast_sum, sum_card_fiberwise_eq_card_filter, Nat.cast_le]
  exact card_le_card (fun x hx => mem_filter.mpr ⟨mem_univ _, h x hx⟩)

omit [AddCommGroup W] [Fintype W] in
private theorem bound (f : Ω → W) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ y, logSize {x | f x = y} ≤ c) (x : W) :
    |mult f x - 1| ≤ exp c := by
  have h0 : 0 ≤ mult f x := Nat.cast_nonneg _
  have hlog : log (mult f x) ≤ c := by
    specialize h x
    have : {y | f y = x} = ({y | f y = x} : Finset Ω) := by ext; simp
    rw [this, logSize, Set.ncard_coe_finset] at h
    exact h
  rw [abs_le]
  rcases h0.eq_or_lt with hx|hx
  · constructor <;> linarith [one_le_exp hc]
  · have := (log_le_iff_le_exp hx).mp hlog
    constructor <;> linarith [one_le_exp hc]

public theorem sparseMatching : SparseMatching := by
  classical
  intro Ω W hΩ _ hW f hn c h
  let := Fintype.ofFinite Ω
  let := Fintype.ofFinite W
  have hc : 0 ≤ c := (logSize_nonneg _).trans (h 0)
  obtain ⟨k, u, hk, hk', hu⟩ := smooth (mult f) hc (bound f c hc h) (mean f hn)
  have : NeZero k := ⟨hk.ne'⟩
  let v y := 𝔼 j, mult f (y - u j)
  have hv : 𝔼 y, v y = 1 := by
    have hmean (a : W) : 𝔼 y, mult f (y - a) = 1 :=
      (Fintype.expect_equiv (Equiv.subRight a) _ _ (fun _ => rfl)).trans (mean f hn)
    unfold v
    rw [expect_comm]
    simp [hmean]
  obtain ⟨G, hG, hG'⟩ := absorb v hv hu
  let t (x : Ω) : Finset W := {z | ∃ j, ∃ g ∈ G, f x + u j + g = z}
  have hall (s : Finset Ω) : s.card ≤ (s.biUnion t).card := by
    let A : Finset W := {y | ∃ x ∈ s, ∃ j, f x + u j = y}
    have ha : s.card ≤ ∑ y ∈ A, v y := by
      unfold v
      rw [← expect_sum_comm]
      exact le_expect univ_nonempty fun j _ =>
        covers f s A _ fun x hx => mem_filter.mpr ⟨mem_univ _, x,hx,j,rfl⟩
    rw [← Nat.cast_le (α := ℝ)]
    apply ha.trans
    apply hG'
    intro g hg y hy
    obtain ⟨-, x,hx,j,rfl⟩ := mem_filter.mp hy
    exact mem_biUnion.mpr ⟨x,hx, mem_filter.mpr ⟨mem_univ _, j,g,hg,rfl⟩⟩
  obtain ⟨p, hp, hp'⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  let e := Equiv.ofBijective _ ((Nat.bijective_iff_injective_and_card p).mpr ⟨hp,hn⟩)
  have he : (Set.range fun x => e x - f x) ⊆ Set.range u + (G : Set W) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨-, j,g,hg,hg'⟩ := mem_filter.mp (hp' x)
    refine ⟨u j, Set.mem_range_self _, g, hg, ?_⟩
    change u j + g = p x - f x
    rw [← hg']
    abel
  refine ⟨e, (logSize_mono he).trans ((logSize_add_le ..).trans ?_)⟩
  have hu' := logSize_range_le u
  rw [Nat.card_fin] at hu'
  linarith [one_le_matchLoss W]

end OAI.Combinatorics.Langlands
