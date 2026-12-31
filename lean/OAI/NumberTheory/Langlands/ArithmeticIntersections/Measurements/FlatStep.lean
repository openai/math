module

public import Mathlib.LinearAlgebra.TensorProduct.Vanishing

/-!
# A linear step for finite-level flatness

For P1 measurements:W:fiber we can work with finite relations on cells rather than
completions at a point.
This file shows how regularity of `p` and torsion
freeness modulo `p` imply the flatness property modulo all `p^n` needed to transport
finite systems of congruences. The base modulo `p` is assumed a valuation ring.

In place of Tor vanishing we use the equational criterion directly. This costs no
growth in the number of variables: given `x : ι → S` satisfying a relation modulo
`p^n`, we can express `x = ∑ j, a_j • y_j` exactly, where all the new scalar vectors
`a_j : ι → R` satisfy the relation modulo `p^n` and again `y : ι → S`.

The key case is one relation modulo `p`. If not all coefficients are divisible by
`p`, one coefficient divides all others modulo `p`. Rewrite the relation and use
torsion freeness to eliminate the corresponding variable modulo `p`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.FlatStep

universe v

open Finset

variable {R : Type*} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {p : R} {ι : Type*} [Fintype ι]

local notation "b" => algebraMap R S p

def Pivot (p : R) (ι : Type*) :=
  ∀ f : ι → R, ¬ (∀ i, p ∣ f i) → ∃ i, ¬ p ∣ f i ∧ ∀ j, ∃ c, p ∣ f j - f i * c

/-- One equational step. -/
private lemma step
    (piv : Pivot p ι)
    (reg : ∀ (r : R) (s : S), ¬ p ∣ r → b ∣ r • s → b ∣ s)
    (f : ι → R) (x : ι → S) (h : b ∣ ∑ i, f i • x i) :
    ∃ (a : ι → ι → R) (y : ι → S),
      (∀ i, x i = ∑ j, a j i • y j) ∧ (∀ j, p ∣ ∑ i, f i * a j i) := by
  classical
  by_cases hall : ∀ i, p ∣ f i
  · refine ⟨fun j i => if j = i then 1 else 0, x, ?_, ?_⟩
    · intro i; simp
    · intro j; simpa using hall j
  obtain ⟨k, hk, ha⟩ := piv f hall
  choose c hc using ha
  let s := univ.erase k
  -- eliminate x k
  have drop : b ∣ x k + ∑ i ∈ s, c i • x i := by
    refine reg (f k) _ hk ?_
    refine (dvd_sub_right h).mp ?_
    rw [← add_sum_erase _ _ (mem_univ k), smul_add, add_sub_add_left_eq_sub,
      smul_sum, ← sum_sub_distrib]
    refine dvd_sum fun i _ => ?_
    rw [← mul_smul, ← sub_smul, Algebra.smul_def]
    exact dvd_mul_of_dvd_left (map_dvd _ (hc i)) _
  obtain ⟨z, hz⟩ := drop
  let d (j : ι) := if j = k then 1 - p else c j
  let y (j : ι) := if j = k then z else x j
  refine ⟨fun j i => (if j = i then 1 else 0) - (if i = k then d j else 0), y, ?_, ?_⟩
  · intro i
    by_cases hi : i = k
    · subst i
      rw [← add_sum_erase _ _ (mem_univ k)]
      simp only [↓reduceIte]
      have hd : (1 - d k) • y k = x k + ∑ i ∈ s, c i • x i := by
        rw [hz]; simp [d, y, Algebra.smul_def]
      rw [hd, add_assoc, ← sum_add_distrib]
      symm
      refine add_eq_left.mpr (sum_eq_zero fun j hj => ?_)
      simp [y, d,(mem_erase.mp hj).1]
    · simpa [hi] using show x i = y i by simp [y, hi]
  · intro j
    simpa [mul_sub, sum_sub_distrib] using show p ∣ f j - f k * d j by
      by_cases hj : j = k
      · simp [hj, d, mul_sub]
      · simpa [d, hj] using hc j

private lemma transform (a : ι → ι → R) (f : ι → R) (y : ι → S) :
    ∑ i, f i • ∑ j, a j i • y j = ∑ j, (∑ i, f i * a j i) • y j := by
  simp only [smul_sum, ← mul_smul]
  rw [sum_comm]
  simp only [sum_smul]

private lemma transform_mul (a : ι → ι → R) (f c : ι → R) :
    ∑ i, f i * ∑ j, a j i * c j = ∑ j, (∑ i, f i * a j i) * c j :=
  transform a f c

private lemma step_pow
    (piv : Pivot p ι)
    (reg : ∀ (r : R) (s : S), ¬ p ∣ r → b ∣ r • s → b ∣ s)
    (cancel : IsLeftRegular b)
    (f : ι → R) (x : ι → S) (n : ℕ) (h : b ^ n ∣ ∑ i, f i • x i) :
    ∃ (a : ι → ι → R) (y : ι → S),
      (∀ i, x i = ∑ j, a j i • y j) ∧ (∀ j, p ^ n ∣ ∑ i, f i * a j i) := by
  induction n generalizing f x with
  | zero =>
    classical
    exact ⟨fun j i => if j = i then 1 else 0, x, by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ'] at h
    obtain ⟨a, y, hxy, ha⟩ := step piv reg f x ((dvd_mul_right ..).trans h)
    choose g hg using ha
    simp_rw [hxy, transform, hg, mul_smul, ← smul_sum] at h
    rw [Algebra.smul_def] at h
    obtain ⟨c, z, hyz, hc⟩ := ih g y (cancel.dvd_cancel_left.mp h)
    refine ⟨fun k i => ∑ j, a j i * c k j, z, ?_, ?_⟩
    · intro i
      simp_rw [hxy, hyz]
      exact transform _ (fun j => a j i) _
    · intro k
      rw [transform_mul, pow_succ']
      simp_rw [hg, mul_assoc, ← mul_sum]
      exact mul_dvd_mul_left p (hc k)

private lemma step_many
    (piv : Pivot p ι)
    (reg : ∀ (r : R) (s : S), ¬ p ∣ r → b ∣ r • s → b ∣ s)
    (cancel : IsLeftRegular b)
    {κ : Type*} (s : Finset κ) (f : κ → ι → R) (x : ι → S) (n : ℕ)
    (h : ∀ l ∈ s, b ^ n ∣ ∑ i, f l i • x i) :
    ∃ (a : ι → ι → R) (y : ι → S),
      (∀ i, x i = ∑ j, a j i • y j) ∧ (∀ l ∈ s, ∀ j, p ^ n ∣ ∑ i, f l i * a j i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun j i => if j = i then 1 else 0, x, by simp, by simp⟩
  | @insert l s _ ih =>
    obtain ⟨a, y, hxy, ha⟩ := ih fun l hl => h l (mem_insert_of_mem hl)
    have t := h l (mem_insert_self ..)
    simp_rw [hxy, transform] at t
    obtain ⟨c, z, hyz, hc⟩ := step_pow piv reg cancel _ _ _ t
    refine ⟨fun k i => ∑ j, a j i * c k j, z, ?_, ?_⟩
    · intro i
      simp_rw [hxy, hyz]
      exact transform _ (fun j => a j i) _
    · intro l' hl k
      rw [transform_mul]
      rcases mem_insert.mp hl with rfl | hl'
      · exact hc k
      · exact dvd_sum fun j _ => dvd_mul_of_dvd_left (ha l' hl' j) _

open TensorProduct

private lemma lc_attach {α : Type*} {M : Type*} [AddCommMonoid M] [Module R M]
    (f : α → M) (k : α →₀ R) (t : Finset α) (h : k.support ⊆ t) :
    Finsupp.linearCombination R f k = ∑ j : t, k j • f j := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset k h _ (by simp)]
  exact (sum_attach ..).symm

variable {M : Type*} [AddCommGroup M] [Module R M]

private lemma relation_test
    {T U : Type*} [AddCommGroup T] [Module R T] [AddCommGroup U] [Module R U]
    (e : T →ₗ[R] U) (he : Function.Surjective e) (m : ι → M) (v : ι → T)
    (h : (∑ i, m i ⊗ₜ[R] e (v i)) = 0) :
    ∃ s : Finset (M × ↥e.ker), ∀ f : T →ₗ[R] R,
      ∑ j ∈ s, f j.2.val • j.1 = ∑ i, f (v i) • m i := by
  have lift : e.lTensor M (∑ i, m i ⊗ₜ[R] v i) = 0 := by simpa
  obtain ⟨z, hz⟩ := (lTensor_exact (M := ↥e.ker) M e.exact_subtype_ker_map he _).mp lift
  obtain ⟨s, rfl⟩ := exists_finset z
  refine ⟨s, fun f => ?_⟩
  apply_fun f.lTensor M at hz
  apply_fun TensorProduct.rid R M at hz
  simpa using hz

/-- Equational form exercising flatness modulo p^n. -/
lemma vanish
    (piv : ∀ (α : Type v) [Fintype α], Pivot p α)
    (reg : ∀ (r : R) (s : S), ¬ p ∣ r → b ∣ r • s → b ∣ s)
    (cancel : IsLeftRegular b)
    (n : ℕ) (hn : ∀ x : M, (p ^ n) • x = 0)
    (m : ι → M) (x : ι → S)
    (h : (∑ i, m i ⊗ₜ[R] x i) = 0) :
    VanishesTrivially R m x := by
  classical
  -- Lift to free presentation of S. Right exactness expresses h by finitely
  -- many relations in S.
  let e := Finsupp.linearCombination R (id : S → S)
  have surj : Function.Surjective e := fun y => ⟨Finsupp.single y 1, by simp [e]⟩
  obtain ⟨s, hz⟩ := relation_test e surj m (fun i => Finsupp.single (x i) 1) (by simpa [e])
  -- Apply step_many to all the S elements involved.
  let t := s.biUnion (fun j => j.2.val.support) ∪ univ.image x
  have tx (i) : x i ∈ t := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have sub (j) (hj : j ∈ s) : j.2.val.support ⊆ t :=
    fun _ ht => mem_union_left _ (mem_biUnion.mpr ⟨j, hj, ht⟩)
  obtain ⟨a, y, hxy, ha⟩ := step_many (piv t) reg cancel s
    (fun j k => j.2.val k) Subtype.val n (fun j hj => by
      have h0 : e j.2.val = 0 := j.2.2
      rw [show e j.2.val = ∑ i : t, j.2.val i • (i : S) from
        lc_attach id j.2.val t (sub j hj)] at h0
      rw [h0]
      exact dvd_zero _)
  let f (j : t) (z : S) := if h : z ∈ t then a j ⟨z, h⟩ else 0
  refine .of_fintype (fun i j => f j (x i)) y (fun i => ?_) (fun j => ?_)
  · simpa [f, tx] using hxy ⟨x i, tx i⟩
  · -- Applying coefficient functional j kills relation side since p^n M=0.
    specialize hz (Finsupp.linearCombination R (f j))
    simp only [Finsupp.linearCombination_single, one_smul] at hz
    rw [← hz]
    refine sum_eq_zero fun l hl => ?_
    have hd : p ^ n ∣ Finsupp.linearCombination R (f j) l.2.val := by
      rw [lc_attach _ _ t (sub l hl)]
      simpa [f] using ha l hl j
    obtain ⟨_, hd⟩ := hd
    rw [hd, mul_smul, hn]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.FlatStep
