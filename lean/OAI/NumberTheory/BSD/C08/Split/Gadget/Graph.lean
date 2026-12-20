module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic

import OAI.NumberTheory.RankCircuits.Cash
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C08.Split.GadgetProof

open Finset Function
open scoped BigOperators

variable {n m : ℕ}

/-- Directed edge, no loop. -/
structure Edge (n : ℕ) where
  i : Fin n
  j : Fin n
  ne : i ≠ j

def Edge.atBit (e : Edge n) : Bool → Fin n
  | false => e.i
  | true => e.j

lemma Edge.atBit_injective (e : Edge n) : Injective e.atBit := by
  rintro (_|_) (_|_) h
  · rfl
  · exact absurd h e.ne
  · exact absurd h.symm e.ne
  · rfl

/-- Directed matching. -/
structure Matching (n m : ℕ) where
  e : Fin m → Edge n
  inj : Injective (fun x : Fin m × Bool => (e x.1).atBit x.2)

private def Matching.nil : Matching n 0 where
  e := Fin.elim0
  inj x := Fin.elim0 x.1

namespace Matching
variable (M : Matching n m)

private def verts : Finset (Fin n) :=
  univ.map ⟨_, M.inj⟩

private lemma mem_verts (x : Fin m) (b : Bool) : (M.e x).atBit b ∈ M.verts :=
  mem_map.mpr ⟨(x, b), mem_univ _, rfl⟩

private def cons (e₀ : Edge n) (h : ∀ b, e₀.atBit b ∉ M.verts) : Matching n (m+1) where
  e := Fin.cons e₀ M.e
  inj := by
    rintro ⟨i, b⟩ ⟨j, c⟩
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cons_zero, Fin.cons_succ]
    · intro he
      rw [e₀.atBit_injective he]
    · intro he
      exact False.elim (h b (he ▸ M.mem_verts _ c))
    · intro he
      exact False.elim (h c (he ▸ M.mem_verts _ b))
    · rename_i i j
      intro he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (M.inj (a₁ := (i,b)) (a₂ := (j,c)) he)
      rfl

/-- Next edge nearly matching the global average. -/
private lemma step {v μ : ℝ} (hn : (8 * m + 2 : ℝ) ≤ μ * n) (hμ : μ < 1)
    (hv : 0 < v) (f : Fin n → Fin n → ℝ) (hf : ∀ i j, 0 ≤ f i j)
    (hle : ∀ i j, f i j ≤ v) :
    ∃ e : Edge n, (∀ b, e.atBit b ∉ M.verts) ∧
      𝔼 i, 𝔼 j, f i j ≤ f e.i e.j + μ * v := by
  have hn' : (0 : ℝ) < n := by cash
  have : NeZero n := ⟨(Nat.cast_pos.mp hn').ne'⟩
  let touch (i : Fin n) : ℝ := if i ∈ M.verts then 1 else 0
  let clash (i j : Fin n) : ℝ := if i = j then 1 else 0
  have ht : 𝔼 i, touch i = m * 2 / (n : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [touch, sum_boole]
    rw [filter_mem_eq_inter, univ_inter]
    simp [verts]
  have hc (i) : 𝔼 j, clash i j = 1 / (n : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [clash]
  let score (i j : Fin n) := f i j - (touch i + touch j + clash i j) * (2 * v)
  have hs : 𝔼 i, 𝔼 j, f i j - μ * v ≤ 𝔼 i, 𝔼 j, score i j := by
    simp only [score, expect_sub_distrib, ← expect_mul, expect_add_distrib, hc,
      Fintype.expect_const, ht]
    apply sub_le_sub_left
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hv.le
    rw [← add_div, ← add_div, div_mul_eq_mul_div]
    apply (div_le_iff₀ hn').mpr
    cash only [hn]
  obtain ⟨i, -, hi⟩ := exists_le_of_le_expect univ_nonempty hs
  obtain ⟨j, -, hj⟩ := exists_le_of_le_expect univ_nonempty hi
  have hnneg : 0 ≤ 𝔼 i, 𝔼 j, f i j :=
    expect_nonneg fun i _ => expect_nonneg fun j _ => hf i j
  have tpos (k) : 0 ≤ touch k := by unfold touch; split <;> norm_num
  have cpos : 0 ≤ clash i j := by unfold clash; split <;> norm_num
  unfold score at hj
  have hd : touch i + touch j + clash i j < 1 := by cash [hle i j]
  have ti : touch i < 1 := by cash only [tpos j, hd, cpos]
  have tj : touch j < 1 := by cash only [tpos i, hd, cpos]
  have c : clash i j < 1 := by cash only [tpos i, tpos j, hd]
  replace ti : i ∉ M.verts := by intro h; simp [touch, h] at ti
  replace tj : j ∉ M.verts := by intro h; simp [touch, h] at tj
  replace c : i ≠ j := by intro h; simp [clash, h] at c
  refine ⟨⟨i,j,c⟩, fun b => ?_, ?_⟩
  · cases b
    · exact ti
    · exact tj
  · change _ ≤ f i j + μ * v
    cash only [hj, tpos i, tpos j, cpos, hv]

end Matching

/-- Matchings short relative to the site count. -/
structure Sparse (n m : ℕ) (μ : ℝ) : Prop where
  pos : 0 < μ
  le : μ ≤ 1
  size : 8 * (m : ℝ) + 2 ≤ (μ / 2) * n

variable {μ : ℝ}

private lemma Sparse.down (hs : Sparse n (m+1) μ) : Sparse n m μ := by
  refine ⟨hs.pos, hs.le, ?_⟩
  have := hs.size
  push_cast at this
  cash

/-- Transfer a uniform bound on matching averages to the pair average. -/
theorem pair_le [NeZero m] (hs : Sparse n m μ)
    (f : Fin n → Fin n → ℝ) (hf : ∀ i j, 0 ≤ f i j) (hle : ∀ i j, f i j ≤ 1)
    {x : ℝ} (h : ∀ M : Matching n m, 𝔼 k, f (M.e k).i (M.e k).j ≤ x) :
    𝔼 i, 𝔼 j, f i j ≤ x + μ := by
  let target := 𝔼 i, 𝔼 j, f i j - μ
  have aux (a) (ha : Sparse n a μ) :
      ∃ M : Matching n a, ∀ k, target ≤ f (M.e k).i (M.e k).j := by
    induction a with
    | zero => exact ⟨Matching.nil, fun k => Fin.elim0 k⟩
    | succ a ih =>
      obtain ⟨M, hM⟩ := ih ha.down
      obtain ⟨e, he, w⟩ := M.step ha.down.size (by cash [hs.le]) one_pos f hf hle
      refine ⟨M.cons e he, fun k => ?_⟩
      cases k using Fin.cases <;> simp only [Matching.cons, Fin.cons_zero, Fin.cons_succ]
      · cash only [w, hs.pos]
      · apply hM
  obtain ⟨M, hM⟩ := aux m hs
  exact sub_le_iff_le_add.mp ((le_expect univ_nonempty (fun k _ => hM k)).trans (h M))

/-- Real indicator. Avoids dependence on decidability instances. -/
def ind (p : Prop) : ℝ := by classical exact if p then 1 else 0

@[simp] lemma ind_pos {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]

@[simp] lemma ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := by simp [ind, h]

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by by_cases h : p <;> simp [h]

lemma ind_le_one (p : Prop) : ind p ≤ 1 := by by_cases h : p <;> simp [h]

lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · simp [hp, h hp]
  · rw [ind_neg hp]
    exact ind_nonneg _

section sampling

variable {X : Type} [Fintype X]
variable (R : X → Fin n → Fin n → Prop)

private def bit (p : Prop) : ℕ := by classical exact if p then 1 else 0

omit [Fintype X] in
private lemma cast_bit (p : Prop) : (bit p : ℝ) = ind p := by
  by_cases h : p <;> simp [h, bit]

/-- Halve the weights seeing a hit, choosing the next edge to guarantee decay. -/
private lemma weight_step (hs : Sparse n m μ) (h : ∀ x, μ ≤ 𝔼 i, 𝔼 j, ind (R x i j))
    (M : Matching n m)
    {v : ℝ} (hv : 0 < v) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (sum_le : ∑ x, w x ≤ v) :
    ∃ e : Edge n, (∀ b, e.atBit b ∉ M.verts) ∧
      ∑ x, w x * (1/2 : ℝ) ^ bit (R x e.i e.j) ≤ v * (1 - μ / 4) := by
  let f (i j) := ∑ x, w x * ind (R x i j)
  have fn (i j) : 0 ≤ f i j :=
    sum_nonneg fun x _ => mul_nonneg (hw x) (ind_nonneg _)
  have fl (i j) : f i j ≤ v :=
    le_trans (sum_le_sum (fun x _ => mul_le_of_le_one_right (hw x) (ind_le_one _))) sum_le
  obtain ⟨e, he, hed⟩ := M.step hs.size (by cash [hs.le]) hv f fn fl
  have havg : (∑ x, w x) * μ ≤ 𝔼 i, 𝔼 j, f i j := by
    simp only [f, expect_sum_comm, ← mul_expect]
    rw [sum_mul]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hw x)
  refine ⟨e, he, ?_⟩
  calc
    _ = (∑ x, w x) - f e.i e.j / 2 := by
      unfold f
      rw [sum_div, ← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      by_cases hp : R x e.i e.j <;> simp [bit, hp]
      ring
    _ ≤ v * (1 - μ / 4) := by cash only [hed, havg, sum_le, hs.le]

private def hits (M : Matching n m) (x : X) : ℕ :=
  ∑ k, bit (R x (M.e k).i (M.e k).j)

private lemma weight_layer (hs : Sparse n m μ) (h : ∀ x, μ ≤ 𝔼 i, 𝔼 j, ind (R x i j))
    {v : ℝ} (hv : 0 < v) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (sum_le : ∑ x, w x ≤ v) :
    ∃ M : Matching n m, ∑ x, w x * (1/2 : ℝ) ^ hits R M x ≤ v * (1 - μ / 4)^m := by
  induction m with
  | zero =>
    exact ⟨Matching.nil, by simpa [hits]⟩
  | succ m ih =>
    obtain ⟨M, hM⟩ := ih hs.down
    have hv' : 0 < v * (1 - μ / 4)^m :=
      mul_pos hv (pow_pos (by cash [hs.le]) _)
    obtain ⟨e, he, hnew⟩ := weight_step R hs.down h M hv'
      (fun x => w x * (1/2 : ℝ) ^ hits R M x)
      (fun x => mul_nonneg (hw x) (by positivity)) hM
    refine ⟨M.cons e he, ?_⟩
    rw [pow_succ, ← mul_assoc]
    apply le_trans (le_of_eq ?_) hnew
    apply sum_congr rfl
    intro x _
    simp only [hits, Fin.sum_univ_succ, Matching.cons, Fin.cons_zero, Fin.cons_succ]
    rw [add_comm, pow_add, ← mul_assoc]

private lemma potential (hs : Sparse n m μ) (h : ∀ x, μ ≤ 𝔼 i, 𝔼 j, ind (R x i j))
    {v : ℝ} (hv : 0 < v) (hcard : (Fintype.card X : ℝ) ≤ v) (D : ℕ) :
    ∃ G : Fin D → Matching n m,
      ∑ x : X, (1/2 : ℝ) ^ (∑ d, hits R (G d) x) ≤ v * (1 - μ / 4)^(D*m) := by
  induction D with
  | zero => exact ⟨Fin.elim0, by simpa⟩
  | succ D ih =>
    obtain ⟨G, hG⟩ := ih
    have hv' : 0 < v * (1 - μ / 4)^(D*m) :=
      mul_pos hv (pow_pos (by cash [hs.le]) _)
    obtain ⟨M, hM⟩ := weight_layer R hs h hv'
      (fun x => (1/2 : ℝ) ^ (∑ d, hits R (G d) x)) (fun _ => by positivity) hG
    refine ⟨Fin.cons M G, ?_⟩
    rw [Nat.succ_mul, pow_add, ← mul_assoc]
    apply le_trans (le_of_eq ?_) hM
    apply sum_congr rfl
    intro x _
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [pow_add, mul_comm]

end sampling

/-- The graph sampling property. The error is additive; the graph contribution here is a
*sum* over the D layers, not an average. -/
def Samples {I : Type} {D : ℕ} (G : Fin D → Matching n m)
    (R : I → I → Prop) (μ : ℝ) : Prop :=
  ∀ x : Fin n → I, 𝔼 i, 𝔼 j, ind (R (x i) (x j)) ≤
    μ + ∑ d, 𝔼 k, ind (R (x ((G d).e k).i) (x ((G d).e k).j))

theorem exists_graph (I : Type) [Finite I] (hμ : 0 < μ) (hμ' : μ ≤ 1) :
    ∃ P : ℕ, 0 < P ∧ ∃ D : ℕ, 0 < D ∧
    ∀ (n m : ℕ), 0 < m → n = P * m →
      Sparse n m μ ∧
      ∀ R : I → I → Prop, ∃ G : Fin D → Matching n m, Samples G R μ := by
  classical
  cases nonempty_fintype I
  let b : ℝ := Fintype.card I + 1
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨P, hp⟩ := exists_nat_gt (20 / μ)
  have hp0 : 0 < P := Nat.cast_pos.mp (lt_trans (by positivity) hp)
  let r := 1 - μ / 4
  have hr : 0 < r := by cash
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one
    (show 0 < (1/2) / b by positivity) (show r < 1 by cash)
  replace ht : b * r^t < 1/2 := (lt_div_iff₀' hb).mp ht
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by
    intro h
    rw [h, pow_zero, mul_one] at ht
    cash)
  let D := t * P
  refine ⟨P, hp0, D, Nat.mul_pos ht0 hp0, fun n m hm hn => ?_⟩
  have mn : m ≤ n := hn ▸ Nat.le_mul_of_pos_left m hp0
  have : NeZero n := ⟨(hm.trans_le mn).ne'⟩
  have hs : Sparse n m μ := by
    refine ⟨hμ, hμ', ?_⟩
    rw [hn, Nat.cast_mul, ← mul_assoc]
    have : 10 ≤ μ / 2 * P := by cash
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
    cash
  refine ⟨hs, fun R => ?_⟩
  -- Run the potential argument indexed by high-density colourings.
  let dens (x : Fin n → I) := 𝔼 i, 𝔼 j, ind (R (x i) (x j))
  let X := {x // μ ≤ dens x}
  have hc : (Fintype.card X : ℝ) ≤ b^n := by
    calc
      _ ≤ (Fintype.card (Fin n → I) : ℝ) := Nat.cast_le.mpr (Fintype.card_subtype_le _)
      _ = (Fintype.card I : ℝ)^n := by rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      _ ≤ b^n := pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _
  let S (x : X) (i j) := R (x.1 i) (x.1 j)
  obtain ⟨G, hG⟩ := potential S hs (fun x => x.2) (pow_pos hb n) hc D
  refine ⟨G, fun x => ?_⟩
  rcases le_total (dens x) μ with h | h
  · exact h.trans (le_add_of_nonneg_right (sum_nonneg fun _ _ =>
      expect_nonneg fun _ _ => ind_nonneg _))
  let z : X := ⟨x,h⟩
  have many : m ≤ ∑ d, hits S (G d) z := by
    refine mn.trans ((pow_le_pow_iff_right_of_lt_one₀ (a := (1/2:ℝ))
      (by norm_num) (by norm_num)).mp ?_)
    calc
      _ ≤ ∑ y : X, (1/2:ℝ) ^ (∑ d, hits S (G d) y) :=
        single_le_sum (fun _ _ => by positivity) (mem_univ z)
      _ ≤ b^n * r^(D*m) := hG
      _ = (b * r^t)^n := by rw [mul_pow, ← pow_mul, hn, ← mul_assoc]
      _ ≤ (1/2)^n := pow_le_pow_left₀ (by positivity) ht.le _
  apply le_trans (b := (1:ℝ))
  · exact expect_le univ_nonempty fun i _ => expect_le univ_nonempty fun j _ => ind_le_one _
  · refine le_trans ?_ (le_add_of_nonneg_left hμ.le)
    simp_rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
    rw [← sum_div, one_le_div (Nat.cast_pos.mpr hm)]
    have := Nat.cast_le (α := ℝ) |>.mpr many
    simp only [hits, Nat.cast_sum, cast_bit] at this
    exact this

end OAI.NumberTheory.BSD.C08.Split.GadgetProof
