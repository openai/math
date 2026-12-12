module

public import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Row operations and invariants in bounded Gaussian elimination

We use the transvections formalized by Sébastien Gouëzel in Mathlib.
Starting from a nonsingular matrix on a finite index set, we propagate
an invariant along a bounded sequence of row operations. The index set
needs no ordering. Each coefficient comes from the current matrix or
from a fixed constant.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open Matrix

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- Diagonal scaling of one coordinate. -/
@[expose] public def diagOne (i : ι) (x : K) : Matrix ι ι K :=
  diagonal (fun j => if j = i then x else 1)

/-- A property of (step number, matrix) preserved by basic row operations.
For convenience include nonsingularity among the invariants. -/
public structure ForwardGauss (P : ℕ → Matrix ι ι K → Prop) : Prop where
  regular {n A} : P n A → A.det ≠ 0
  add {n A i j x} : P n A → i ≠ j → x = 1 ∨ x = -A i j →
    P (n + 1) (transvection i j x * A)
  scale {n A i} : P n A → A i i ≠ 0 →
    P (n + 1) (diagOne i (A i i)⁻¹ * A)

private def Clean (s : Finset ι) (A : Matrix ι ι K) : Prop :=
  ∀ i ∈ s, ∀ j, A j i = if j = i then 1 else 0

variable {s : Finset ι} {A : Matrix ι ι K} {i j : ι}

-- If we are cleaning column i next, a nonzero determinant term uses
-- some non-cleaned row j there.
private lemma Clean.pivot (h : Clean s A) (hA : A.det ≠ 0) (hi : i ∉ s) :
    ∃ j ∉ s, A j i ≠ 0 := by
  rw [det_apply'] at hA
  obtain ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
  rw [mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hπ
  refine ⟨π i, fun hmem => ?_, hπ.2 i (Finset.mem_univ _)⟩
  have hne : π (π i) ≠ π i := fun he => hi (π.injective he ▸ hmem)
  exact hπ.2 (π i) (Finset.mem_univ _) ((h _ hmem _).trans (ite_eq_right hne))

private lemma Clean.add (h : Clean s A) (hj : j ∉ s) (i : ι) (x : K) :
    Clean s (transvection i j x * A) := by
  intro b hb a
  have hne : j ≠ b := fun he => hj (he.symm ▸ hb)
  by_cases ha : a = i
  · rw [ha, transvection_mul_apply_same, h _ hb j, ite_eq_right hne, mul_zero, add_zero, h _ hb]
  · rw [transvection_mul_apply_of_ne _ _ _ _ ha, h _ hb]

private lemma Clean.scale (h : Clean s A) (hi : i ∉ s) (x : K) :
    Clean s (diagOne i x * A) := by
  intro b hb a
  have hne : i ≠ b := fun he => hi (he.symm ▸ hb)
  by_cases ha : a = i <;> simp [diagOne, ha, h _ hb, hne]

namespace ForwardGauss

variable {P : ℕ → Matrix ι ι K → Prop} {n : ℕ}

private lemma pivot (g : ForwardGauss P) (hp : P n A) (h : Clean s A) (hi : i ∉ s) :
    ∃ m ≤ n + 1, ∃ B, P m B ∧ Clean s B ∧ B i i ≠ 0 := by
  by_cases hd : A i i = 0
  · obtain ⟨j, hj, hji⟩ := h.pivot (g.regular hp) hi
    have hne : i ≠ j := by rintro rfl; exact hji hd
    refine ⟨_, le_rfl, _, g.add hp hne (.inl rfl), h.add hj _ _, ?_⟩
    rwa [transvection_mul_apply_same, hd, zero_add, one_mul]
  · exact ⟨_, Nat.le_succ _, _, hp, h, hd⟩

private lemma clearColumn (g : ForwardGauss P) (hp : P n A) (h : Clean s A) (hi : i ∉ s)
    (t : Finset ι) (ht : i ∉ t) :
    ∃ m ≤ n + 2 + t.card, ∃ B, P m B ∧ Clean s B ∧ B i i = 1 ∧ ∀ j ∈ t, B j i = 0 := by
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨m, hm, B, hp', h', hd⟩ := g.pivot hp h hi
    refine ⟨m + 1, by omega, _, g.scale hp' hd, h'.scale hi _, ?_, by simp⟩
    rw [diagOne, diagonal_mul, ite_eq_left rfl, inv_mul_cancel₀ hd]
  | @insert j t hj ih =>
    rw [Finset.mem_insert, not_or] at ht
    obtain ⟨m, hm, B, hp', h', hd, hz⟩ := ih ht.2
    rw [Finset.card_insert_of_notMem hj]
    refine ⟨m + 1, by omega, _, g.add hp' (Ne.symm ht.1) (.inr rfl), h'.add hi _ _, ?_, ?_⟩
    · rwa [transvection_mul_apply_of_ne _ _ _ _ ht.1]
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rw [transvection_mul_apply_same, hd, mul_one, add_neg_cancel]
    · have hne : a ≠ j := fun he => hj (he ▸ ha')
      rw [transvection_mul_apply_of_ne _ _ _ _ hne, hz _ ha']

private lemma columns (g : ForwardGauss P) (hp : P 0 A) (s : Finset ι) :
    ∃ n ≤ s.card * (2 + Fintype.card ι), ∃ B, P n B ∧ Clean s B := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, Nat.zero_le _, _, hp, by simp [Clean]⟩
  | @insert i s hi ih =>
    obtain ⟨n, hn, B, hB, h⟩ := ih
    let t := Finset.univ.erase i
    obtain ⟨m, hm, C, hC, h', hd, hz⟩ := g.clearColumn hB h hi t (Finset.notMem_erase _ _)
    have ht : t.card ≤ Fintype.card ι := Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem hi, add_mul, one_mul]
    refine ⟨m, by omega, C, hC, fun b hb a => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · split_ifs with he
      · rwa [he]
      · exact hz a (Finset.mem_erase.mpr ⟨he, Finset.mem_univ _⟩)
    · exact h' _ hb' _

/-- Propagate to the identity matrix, in a bounded number of steps. -/
public theorem reach (g : ForwardGauss P) (hp : P 0 A) :
    ∃ n ≤ Fintype.card ι * (2 + Fintype.card ι), P n 1 := by
  obtain ⟨n, hn, B, hB, h⟩ := g.columns hp Finset.univ
  have he : B = 1 := Matrix.ext fun i j =>
    (h _ (Finset.mem_univ j) i).trans Matrix.one_apply.symm
  exact ⟨n, hn, he ▸ hB⟩

end ForwardGauss

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
