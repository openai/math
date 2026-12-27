module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Spot
import Mathlib.Algebra.Order.Ring.IsNonarchimedean

/-!
# Weighted coefficients and convolution
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid

open Finset Real
open scoped Classical

namespace Spot

variable {F : Level} (S : Spot F) {ι : Type}

def Bound (w : ι → ℝ) (f : ι → Qbar) (z : ℝ) : Prop := ∀ i, S.abs (f i) ≤ exp (w i - z)

def Better (w : ι → ℝ) (f : ι → Qbar) (z : ℝ) : Prop := ∀ i, S.abs (f i) < exp (w i - z)

/-- Unique peak at an index; negative log-amplitude there is z-w(i). -/
structure Peak (w : ι → ℝ) (f : ι → Qbar) (z : ℝ) (i : ι) : Prop where
  top : S.abs (f i) = exp (w i - z)
  strict (j) : j ≠ i → S.abs (f j) < exp (w j - z)

lemma sum_le {u : Finset ι} {f : ι → Qbar} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ i ∈ u, S.abs (f i) ≤ x) :
    S.abs (∑ i ∈ u, f i) ≤ x := by
  obtain rfl | ne := u.eq_empty_or_nonempty
  · simpa
  exact (S.ultra.apply_sum_le_sup ne).trans (sup'_le _ _ h)

lemma sum_lt {u : Finset ι} {f : ι → Qbar} {x : ℝ} (hx : 0 < x)
    (h : ∀ i ∈ u, S.abs (f i) < x) :
    S.abs (∑ i ∈ u, f i) < x := by
  obtain rfl | ne := u.eq_empty_or_nonempty
  · simpa
  exact (S.ultra.apply_sum_le_sup ne).trans_lt ((sup'_lt_iff ..).mpr h)

variable {S} {w : ι → ℝ} {f g : ι → Qbar} {x y : ℝ} {i : ι}

lemma Bound.mono (hf : S.Bound w f x) (h : y ≤ x) : S.Bound w f y :=
  fun j ↦ (hf j).trans (by gcongr)

lemma Peak.bound (hf : S.Peak w f x i) : S.Bound w f x :=
  fun j ↦ if h : j = i then by subst j; exact hf.top.le else (hf.strict j h).le

lemma Peak.ne (hf : S.Peak w f x i) : f i ≠ 0 := by
  intro h
  exact (exp_pos _).ne (by rw [← hf.top, h, map_zero])

lemma Peak.unit (hf : S.Peak w f (w i) i) : S.abs (f i) = 1 := by simpa using hf.top

lemma Peak.times (hf : S.Peak w f x i) {a} (ha : S.abs a = exp (-y)) :
    S.Peak w (fun j ↦ a * f j) (y+x) i := by
  have split j : w j - (y+x) = -y + (w j - x) := by ring
  constructor
  · rw [map_mul, ha, hf.top, split, exp_add]
  · intro j ne
    rw [map_mul, ha, split, exp_add]
    exact mul_lt_mul_of_pos_left (hf.strict j ne) (exp_pos _)

lemma Peak.ratio (hf : S.Peak w f x i) (he : ∀ j, S.abs (f j) = S.abs (g j)) :
    S.Peak w g x i :=
  ⟨(he i).symm.trans hf.top, fun j ne ↦ (he j).symm.trans_lt (hf.strict j ne)⟩

variable [Add ι] {diag : ι → Finset (ι × ι)}

lemma Bound.conv (hf : S.Bound w f x) (hg : S.Bound w g y)
    (hd : ∀ k p, p ∈ diag k ↔ p.1 + p.2 = k) (wa : ∀ i j, w (i+j) = w i + w j) :
    S.Bound w (fun k ↦ ∑ p ∈ diag k, f p.1 * g p.2) (x+y) := by
  intro k
  apply S.sum_le (exp_pos _).le
  intro p hp
  rw [map_mul, ← (hd _ _).mp hp, wa, add_sub_add_comm, exp_add]
  exact mul_le_mul (hf _) (hg _) (S.abs.nonneg _) (exp_pos _).le

lemma Peak.conv {j} (hf : S.Peak w f x i) (hg : S.Peak w g y j)
    (hd : ∀ k p, p ∈ diag k ↔ p.1 + p.2 = k) (wa : ∀ i j, w (i+j) = w i + w j) :
    S.Peak w (fun k ↦ ∑ p ∈ diag k, f p.1 * g p.2) (x+y) (i+j) := by
  have lt k p (hp : p ∈ diag k) (ne : p ≠ (i,j)) :
      S.abs (f p.1 * g p.2) < exp (w k - (x+y)) := by
    rw [map_mul, ← (hd _ _).mp hp, wa, add_sub_add_comm, exp_add]
    by_cases h : p.1 = i
    · rw [h, hf.top]
      exact mul_lt_mul_of_pos_left (hg.strict _ (fun e ↦ ne (Prod.ext h e))) (exp_pos _)
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hf.strict _ h) (hg.bound _)
      (S.abs.nonneg _) (exp_pos _)
  constructor
  · have eq : S.abs (f i * g j) = exp (w (i+j) - (x+y)) := by
      rw [map_mul, hf.top, hg.top, wa, add_sub_add_comm, exp_add]
    exact (S.ultra.apply_sum_eq_of_lt (fun p => f p.1 * g p.2) S.abs.map_neg
      ((hd _ (i,j)).mpr rfl) (fun p hp ne ↦ (lt _ p hp ne).trans_eq eq.symm)).trans eq
  · intro k hk
    exact S.sum_lt (exp_pos _) (fun p hp ↦ lt _ p hp (by
      rintro rfl; exact hk ((hd _ _).mp hp).symm))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Grid.Spot
