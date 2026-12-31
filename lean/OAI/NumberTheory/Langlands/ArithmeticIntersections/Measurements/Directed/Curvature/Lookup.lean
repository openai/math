module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature.Mask
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Padding and lookup for bin realizations

A mask can be put in bins allowing **more** slots than its active count. Send active symbols
to some slots and ignore the other slots. For inactive symbols we need to carry unchanged,
use the idle index and (for overflow) tag symbols; pre-select tag on first register inputs.
This direct padding avoids expanding extra gates.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

open Finset

variable {ι J S T U : Type} {d Q : ι → Type} {g : RatGate d}

private lemma sum_bin {L : Type} [Fintype L] [Fintype T] (z : L → CellMat d J)
    (h : ∀ j, Bin g S Q T (z j)) : Bin g S Q (L × T) (∑ j, z j) := by
  choose A B h using h
  refine ⟨fun i t => A t.1 i t.2, fun i t => B t.1 i t.2, fun y x => ?_⟩
  simp_rw [Matrix.sum_apply, h, finsum_eq_sum_of_fintype]
  rw [Fintype.sum_prod_type]

variable [Fintype ι] [Nonempty ι]

private lemma lift_bin [Fintype T] [Fintype U]
    {z : CellMat d J} (hz : Bin g S Q T z) (h : Fintype.card T ≤ Fintype.card U) :
    Bin g S Q U z := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  obtain ⟨A, B, hz⟩ := hz
  refine ⟨fun i => Function.extend e (A i) 0, fun i => Function.extend e (B i) 0,
    fun y x => ?_⟩
  rw [hz, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
  · intro t ht
    simp_rw [Function.extend_apply' _ _ _ ht, finprod_eq_prod_of_fintype]
    simp
  · simp [e.injective.extend_apply]

variable [Fintype S] [∀ i, Fintype (d i)] [∀ i, Fintype (Q i)]

private lemma table_bin [Fintype T]
    (enc : ∀ i, (J → d i) → T × Q i)
    (inn out : ∀ i, (J → d i) → S → d i)
    (a : ℚ) (z : CellMat d J)
    (eq : ∀ y x, (∀ i, enc i (y i) = enc i (x i)) →
      z y x = powers g (fun i => out i (y i)) (fun i => inn i (x i)) * a)
    (zero : ∀ y x, ¬(∀ i, enc i (y i) = enc i (x i)) → z y x = 0) :
    Bin g S Q (ι → T) z := by
  classical
  let j₀ := Classical.arbitrary ι
  refine ⟨fun i t v => Matrix.of fun q b =>
      if q = (enc i b).2 then
        if t i = (enc i b).1 ∧ v = inn i b then (if i = j₀ then a else 1) else 0
      else 0,
    fun i t v => Matrix.of fun b q =>
      if v = out i b ∧ enc i b = (t i, q) then 1 else 0,
    fun y x => ?_⟩
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, Matrix.of_apply]
  simp_rw [mul_ite_zero, sum_ite_eq', ite_eq_left (mem_univ _), ite_zero_mul, Fintype.prod_ite_zero]
  simp_rw [forall_and]
  simp only [← funext_iff, ite_and, mul_ite_zero]
  simp
  simp only [funext_iff]
  split
  · exact eq _ _ ‹_›
  · exact zero _ _ ‹_›

variable [Fintype J] [∀ i, Nonempty (d i)]

private lemma single_bin [Fintype T] (hg : involution g) (M : Finset J)
    (hS : M.card ≤ Fintype.card S)
    (hQ : ∀ i, Fintype.card (d i) ^ (Fintype.card J - M.card)
      ≤ Fintype.card T * Fintype.card (Q i))
    (a : ℚ) :
    Bin g S Q (ι → T) (a • masked g M) := by
  classical
  have hc (i : ι) : Fintype.card ({j // j ∉ M} → d i) ≤ Fintype.card (T × Q i) := by
    rw [Fintype.card_fun, Fintype.card_subtype_compl]
    simpa using hQ i
  let e (i : ι) := (Function.Embedding.nonempty_of_card_le (hc i)).some
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card M ≤ Fintype.card S by simpa using hS)
  obtain ⟨b, c, hbc⟩ := hg.exists_ne_zero
  let slot (x : ∀ i, d i) (i : ι) (f : J → d i) : S → d i :=
    Function.extend s (fun j => f j) (fun _ => x i)
  let scale (t : S) := if t ∈ Set.range s then 1 else (g b c)⁻¹
  refine table_bin (fun i f => e i (fun j => f j.val)) (slot c) (slot b)
    ((∏ t, scale t) * a) _ ?_ ?_
  · intro y x h
    rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm a]
    congr 1
    simp only [masked, powers, Matrix.of_apply, finprod_eq_prod_of_fintype,
      ← prod_mul_distrib]
    trans ∏ j : M, g (fun i => y i j) (fun i => x i j)
    · symm
      refine Fintype.prod_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
      · intro j hj
        have hj' : j ∉ M := fun hj' => hj ⟨⟨j,hj'⟩, rfl⟩
        have hx : (fun i => y i j) = fun i => x i j := by
          funext i
          exact congrFun ((e i).injective (h i)) ⟨j, hj'⟩
        rw [hx]
        simp [switch, hj']
      · intro j
        simp [switch, j.property]
    · refine Fintype.prod_of_injective s s.injective _ _ ?_ ?_
      · intro t ht
        simp only [slot, scale, Function.extend_apply' _ _ _ ht, ite_eq_right ht]
        exact mul_inv_cancel₀ hbc
      · intro j
        simp [slot, scale, s.injective.extend_apply]
  · intro y x h
    rw [Matrix.smul_apply, smul_eq_mul]
    apply mul_eq_zero_of_right
    obtain ⟨i, hi⟩ := not_forall.mp h
    obtain ⟨⟨j,hj⟩, hxy⟩ := Function.ne_iff.mp (ne_of_apply_ne _ hi)
    simp only [masked, Matrix.of_apply, finprod_eq_prod_of_fintype]
    refine prod_eq_zero (mem_univ j) ?_
    have hx : (fun i => y i j) ≠ fun i => x i j :=
      fun h => hxy (congrFun h i)
    simp [switch, hj, hx]

/-- Realize the total contribution from one bin of masks.
We reserve `n` overflow bits per register for carrying idle information. -/
public lemma masks_bin {L : Type} [Fintype L] [Fintype U]
    (hg : involution g)
    (m : L → Finset J) (a : L → ℚ) (n : ℕ)
    (hS : ∀ i, (m i).card ≤ Fintype.card S)
    (hQ : ∀ i j, Fintype.card (d j) ^ (Fintype.card J - (m i).card)
      ≤ 2 ^ n * Fintype.card (Q j))
    (hU : Fintype.card L * (2 ^ n) ^ Fintype.card ι ≤ Fintype.card U) :
    Bin g S Q U (∑ i, a i • masked g (m i)) := by
  classical
  refine lift_bin (T := L × (ι → Fin (2 ^ n))) (sum_bin _ fun i => ?_) ?_
  · exact single_bin hg _ (hS i) (by simpa using hQ i) _
  · simpa using hU

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature
