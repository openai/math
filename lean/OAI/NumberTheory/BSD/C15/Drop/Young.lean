module

public import OAI.NumberTheory.BSD.AG.FMat.Order
public import OAI.NumberTheory.BSD.AG.Widths.Cross

/-!
# Weighted Cauchy for width inequalities

`YoungW c x A` is a certificate for the matrix inequality
`t • outer x ≤ A` whenever `0 ≤ t` and `t * c ≤ 1`.
Importantly these certificates **add**, so it suffices to budget for
each summand in x.
-/

noncomputable section
open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

open FMat

@[expose] public section

def YoungW {K : Type*} [SMul K Width] (c : K) (x : MarkRow) (A : Width) : Prop :=
  ∀ z : MarkRow, crossW x z ≤ A + c • outer z

namespace YoungW

variable {K : Type*} [Field K] [Algebra K ℂ]
variable {c d : K} {x y : MarkRow} {A B : Width}

theorem nonneg (h : YoungW c x A) : 0 ≤ A := by simpa using h 0

theorem zero : YoungW (0 : K) 0 0 := by intro; simp

theorem add (hx : YoungW c x A) (hy : YoungW d y B) :
    YoungW (c+d) (x+y) (A+B) := by
  intro z
  rw [crossW_add_left, add_smul, add_add_add_comm A]
  exact add_le_add (hx z) (hy z)

theorem neg (hx : YoungW c x A) : YoungW c (-x) A := by
  intro z
  simpa only [crossW_neg_left, crossW_neg_right, outer_neg] using hx (-z)

theorem sub (hx : YoungW c x A) (hy : YoungW d y B) :
    YoungW (c+d) (x-y) (A+B) := by rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem sum {ι : Type*} {s : Finset ι} {c : ι → K} {x : ι → MarkRow}
    {A : ι → Width} (h : ∀ i ∈ s, YoungW (c i) (x i) (A i)) :
    YoungW (∑ i ∈ s, c i) (∑ i ∈ s, x i) (∑ i ∈ s, A i) := by
  intro z
  rw [crossW_sum_left, Finset.sum_smul, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i hi => h i hi z)

theorem basic : YoungW (1 : K) x (outer x) := by
  intro z
  rw [one_smul, ← sub_nonneg, ← outer_sub]
  exact outer_nonneg _

variable [StarRing K] [TrivialStar K] [StarModule K ℂ]

theorem scale (hx : YoungW c x A) (t : K) : YoungW (c*t^2) (t • x) A := by
  intro z
  rw [crossW_smul_left, ← crossW_smul_right, mul_smul, ← outer_smul_of_trivial]
  exact hx _

variable [LinearOrder K] [PosSMulMono K Width]

theorem smul (hx : YoungW c x A) {t : K} (ht : 0 ≤ t) :
    YoungW (t*c) (t • x) (t • A) := by
  intro z
  rw [crossW_smul_left, mul_smul, ← smul_add]
  exact smul_le_smul_of_nonneg_left (hx z) ht

theorem single {a : K} (ha : 0 < a) (x : MarkRow) :
    YoungW (1/a) x (a • outer x) := by
  have h := (basic (x := x) (K := K)).smul ha.le |>.scale a⁻¹
  rw [inv_smul_smul₀ ha.ne', mul_one] at h
  rw [show 1/a = a * a⁻¹ ^ 2 by field_simp]
  exact h

theorem single_scale {a : K} (ha : 0 < a) (t : K) (x : MarkRow) :
    YoungW (t^2/a) (t • x) (a • outer x) := by
  rw [show t^2/a = 1/a * t^2 by ring]
  exact (single ha x).scale _

variable [IsStrictOrderedRing K]

omit [StarRing K] [TrivialStar K] [StarModule K ℂ] in
theorem mono (hx : YoungW c x A) (hcd : c ≤ d) (hab : A ≤ B) :
    YoungW d x B := by
  intro z
  refine (hx z).trans (add_le_add hab ?_)
  rw [← sub_nonneg, ← sub_smul]
  exact smul_nonneg (sub_nonneg.mpr hcd) (outer_nonneg _)

theorem bound (hx : YoungW c x A) {t : K} (ht : 0 ≤ t) (h : t*c ≤ 1) :
    t • outer x ≤ A := by
  have h₁ := hx (t • x)
  rw [crossW_smul_right, crossW_self, outer_smul_of_trivial, ← mul_smul,
      two_smul, smul_add] at h₁
  apply le_of_add_le_add_right
  apply h₁.trans
  rw [add_le_add_iff_left, ← sub_nonneg, ← sub_smul]
  have h' := mul_le_mul_of_nonneg_right h ht
  rw [mul_comm t, mul_assoc, ← pow_two, one_mul] at h'
  exact smul_nonneg (sub_nonneg.mpr h') (outer_nonneg _)

theorem outer_le (hx : YoungW c x A) (hc : 0 < c) : outer x ≤ c • A := by
  have h := smul_le_smul_of_nonneg_left
    (hx.bound (inv_nonneg.mpr hc.le) (inv_mul_cancel₀ hc.ne').le) hc.le
  rwa [smul_inv_smul₀ hc.ne'] at h

theorem outer_sum_le {ι : Type*} (s : Finset ι) (x : ι → MarkRow) :
    outer (∑ i ∈ s, x i) ≤ (s.card : K) • ∑ i ∈ s, outer (x i) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  refine YoungW.outer_le ?_ (Nat.cast_pos.mpr hs.card_pos)
  rw [show (s.card : K) = ∑ _i ∈ s, (1:K) by simp]
  exact YoungW.sum (fun _ _ => YoungW.basic)

end YoungW

end

end OAI.NumberTheory.BSD
