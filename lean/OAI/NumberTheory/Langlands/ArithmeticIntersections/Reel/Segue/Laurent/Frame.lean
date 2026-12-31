module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Tactic.LinearCombination

/-!
# A few rules for approximation by Laurent columns

For Paper 1 `mixed:sections`. Cauchy columns have poles at exterior points.
We can approximate their principal parts using a **fixed** Laurent basis. This file
is the elementary algebra of doing so at an adequate rate (degree linear in pole
order and desired log accuracy), including cost and field control. No analytic
hypotheses here.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Laurent

open IsUltrametricDist

structure Frame (K : Type) [NormedField K] (X I : Type) where
  field : Subfield K
  zone : Set X
  col : I → X → K

namespace Frame

variable {K : Type} [NormedField K] {X I : Type} [Fintype I]
  (L : Frame K X I)

/-- Approximate by a linear combination of columns. -/
def Fits (B ε : ℝ) (f : X → K) : Prop :=
  ∃ c : I → K, (∀ i, c i ∈ L.field) ∧ (∀ i, ‖c i‖ ≤ B) ∧
    ∀ x ∈ L.zone, ‖f x - ∑ i, L.col i x * c i‖ ≤ ε

variable {L} {B ε B' ε' : ℝ} {f g : X → K}

theorem Fits.congr (hf : L.Fits B ε f) (he : ∀ x ∈ L.zone, f x = g x) :
    L.Fits B ε g := by
  obtain ⟨c, h, h', h''⟩ := hf
  refine ⟨c, h, h', fun x hx => ?_⟩
  rw [← he x hx]
  exact h'' x hx

theorem Fits.mono (hf : L.Fits B ε f) (hB : B ≤ B') (hε : ε ≤ ε') : L.Fits B' ε' f := by
  obtain ⟨c, h, h', h''⟩ := hf
  exact ⟨c, h, fun i => (h' i).trans hB, fun x hx => (h'' x hx).trans hε⟩

theorem Fits.of_small (hB : 0 ≤ B) (hf : ∀ x ∈ L.zone, ‖f x‖ ≤ ε) :
    L.Fits B ε f := by
  refine ⟨fun _ => 0, fun _ => L.field.zero_mem, ?_, ?_⟩
  · simpa using fun _ : I => hB
  · simpa using hf

theorem fits_col (L : Frame K X I) (j : I) : L.Fits 1 0 (L.col j) := by
  classical
  refine ⟨fun i => if i = j then 1 else 0, fun i => ?_, fun i => ?_, ?_⟩
  · by_cases h : i = j <;> simp [h]
  · by_cases h : i = j <;> simp [h]
  · simp

theorem Fits.mul {a : K} (hf : L.Fits B ε f) (ha : a ∈ L.field)
    {A : ℝ} (ha' : ‖a‖ ≤ A) : L.Fits (A * B) (A * ε) (fun x => a * f x) := by
  obtain ⟨c, h, h', h''⟩ := hf
  have hA := (norm_nonneg a).trans ha'
  refine ⟨fun i => c i * a, fun i => L.field.mul_mem (h i) ha, ?_, ?_⟩
  · intro i
    simp only [mul_comm _ a, norm_mul]
    exact mul_le_mul ha' (h' i) (norm_nonneg _) hA
  · intro x hx
    simp only [← mul_assoc, ← Finset.sum_mul]
    rw [mul_comm _ a, ← mul_sub, norm_mul]
    exact mul_le_mul ha' (h'' x hx) (norm_nonneg _) hA

theorem Fits.unit_mul {a : K} (hf : L.Fits B ε f) (ha : a ∈ L.field)
    (ha' : ‖a‖ ≤ 1) : L.Fits B ε (fun x => a * f x) := by
  simpa only [one_mul] using hf.mul ha ha'

variable [IsUltrametricDist K]

theorem Fits.add (hf : L.Fits B ε f) (hg : L.Fits B ε g) :
    L.Fits B ε (fun x => f x + g x) := by
  obtain ⟨c, h, h', h''⟩ := hf
  obtain ⟨d, e, e', e''⟩ := hg
  refine ⟨fun i => c i + d i, fun i => L.field.add_mem (h i) (e i), ?_, ?_⟩
  · exact fun i => (norm_add_le_max ..).trans (max_le (h' i) (e' i))
  · intro x hx
    simp only [mul_add, Finset.sum_add_distrib, add_sub_add_comm]
    exact (norm_add_le_max ..).trans (max_le (h'' x hx) (e'' x hx))

theorem Fits.sum {ι : Type*} {s : Finset ι} {F : ι → X → K}
    (hB : 0 ≤ B) (he : 0 ≤ ε) (hf : ∀ i ∈ s, L.Fits B ε (F i)) :
    L.Fits B ε (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .of_small hB (by simpa using fun _ _ => he)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

variable {U T S Y : X → K}

/-- Recenter the disk gauge coordinate (`Y`). -/
theorem fits_pos {n : ℕ}
    (hbasis : ∀ k ≤ n, L.Fits B ε (fun x => Y x ^ k * U x))
    {d a : K}
    (hd : d ∈ L.field) (ha : a ∈ L.field) (hd' : ‖d‖ ≤ 1) (ha' : ‖a‖ ≤ 1)
    (hT : ∀ x ∈ L.zone, T x = d + a * Y x) :
    L.Fits B ε (fun x => T x ^ n * U x) := by
  suffices ∀ i k : ℕ, i + k ≤ n →
      L.Fits B ε (fun x => T x ^ i * (Y x ^ k * U x)) by
    simpa only [pow_zero, one_mul] using this n 0 (by simp)
  intro i
  induction i with
  | zero =>
    intro k hk
    simpa only [pow_zero, one_mul] using hbasis k (by omega)
  | succ i ih =>
    intro k hk
    refine (((ih k (by omega)).unit_mul hd hd').add
      ((ih (k + 1) (by omega)).unit_mul ha ha')).congr ?_
    intro x hx
    rw [hT x hx]
    ring

/-- Geometric-series approximation with cost independent of pole order.
`Y` can be the positive or negative gauge coordinate. -/
theorem fits_neg {N : ℕ}
    (hbasis : ∀ k < N, L.Fits 1 0 (fun x => Y x ^ k * U x))
    (hy : ∀ x ∈ L.zone, ‖Y x‖ ≤ 1)
    (hu : ∀ x ∈ L.zone, ‖U x‖ ≤ 1)
    {q : ℝ} {a : K}
    (ha : a ∈ L.field) (ha' : ‖a‖ ≤ q) (hq : q < 1) :
    ∀ m k : ℕ, m + k ≤ N → ∀ i : ℕ,
      L.Fits 1 (q ^ m) (fun x => (1 - a * Y x)⁻¹ ^ i * (Y x ^ k * U x)) := by
  have hq0 := (norm_nonneg a).trans ha'
  have norm_one_sub : ∀ x ∈ L.zone, ‖1 - a * Y x‖ = 1 := by
    intro x hx
    have h : ‖-(a * Y x)‖ < ‖(1 : K)‖ := by
      rw [norm_neg, norm_mul, norm_one]
      exact ((mul_le_of_le_one_right (norm_nonneg _) (hy x hx)).trans ha').trans_lt hq
    rw [sub_eq_add_neg, norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le, norm_one]
  intro m
  induction m with
  | zero =>
    intro k _ i
    refine .of_small zero_le_one ?_
    intro x hx
    rw [norm_mul, norm_pow, norm_inv, norm_one_sub x hx, norm_mul, norm_pow,
      inv_one, one_pow, one_mul, pow_zero]
    exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (hu x hx)).trans
      (pow_le_one₀ (norm_nonneg _) (hy x hx))
  | succ m ih =>
    intro k hk i
    induction i with
    | zero =>
      simpa only [pow_zero, one_mul] using
        (hbasis k (by omega)).mono le_rfl (pow_nonneg hq0 (m + 1))
    | succ i h =>
      have h' := (ih (k + 1) (by omega) (i + 1)).mul ha ha'
      rw [mul_one, ← pow_succ'] at h'
      refine (h.add (h'.mono hq.le le_rfl)).congr ?_
      intro x hx
      have hx' : 1 - a * Y x ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [norm_one_sub x hx]; exact one_ne_zero)
      linear_combination - ((1 - a * Y x)⁻¹ ^ i * Y x ^ k * U x) * mul_inv_cancel₀ hx'

/-- Allow multiplication by fixed powers of a recentered disk gauge.
`T` and `S` are `z` centered at two different points. -/
theorem fits_shift {n : ℕ}
    (hpos : ∀ k ≤ n, L.Fits B ε (fun x => T x ^ k * U x))
    (hneg : ∀ k ≤ n, L.Fits B ε (fun x => (S x)⁻¹ ^ k * U x))
    {d : K}
    (hd : d ∈ L.field) (hd' : ‖d‖ ≤ 1)
    (hS : ∀ x ∈ L.zone, S x ≠ 0)
    (hT : ∀ x ∈ L.zone, T x = S x + d) :
    ∀ i ≤ n, ∀ k ≤ n, L.Fits B ε (fun x => T x ^ i * ((S x)⁻¹ ^ k * U x)) := by
  intro i
  induction i with
  | zero =>
    intro _ k hk
    simpa only [pow_zero, one_mul] using hneg k hk
  | succ i ih =>
    intro hi k
    cases k with
    | zero =>
      intro _
      simpa only [pow_zero, one_mul] using hpos _ hi
    | succ k =>
      intro hk
      specialize ih (by omega)
      refine ((ih k (by omega)).add ((ih _ hk).unit_mul hd hd')).congr ?_
      intro x hx
      rw [hT x hx]
      linear_combination - ((S x + d) ^ i * (S x)⁻¹ ^ k * U x) * mul_inv_cancel₀ (hS x hx)

end Frame
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Segue.Laurent
