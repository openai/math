module

public import Mathlib.RingTheory.Ideal.Span
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Countable

/-!
# Apportionment by polynomial interpolation

For a primitive tuple, write z for its polynomial. Suppose we invert
values of z at separated parameters. To estimate the total defect of
such fractions, we write a diagonal matrix of them, modulo admissible
entries, as a matrix of rank at most the tuple length, independently of
the number of parameters.

This file proves the interpolation lemma behind the decomposition:
`z`-power residue data at separated points can be interpolated by a
polynomial of degree below the tuple length.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms

open Matrix

variable {A : Type} [CommRing A] {d : ℕ}

private def val (x : A) (b : Fin d → A) : A := ∑ i, x ^ i.val * b i

private lemma unit_v (x : Fin d → A)
    (hs : ∀ i j, i ≠ j → IsUnit (x i - x j)) :
    IsUnit (vandermonde x) := by
  rw [isUnit_iff_isUnit_det, det_vandermonde]
  simp only [IsUnit.prod_iff]
  exact fun i _ j hj => hs _ _ (Finset.mem_Ioi.mp hj).ne'

private lemma val_span (x : Fin d → A) (b : Fin d → A)
    (hs : ∀ i j, i ≠ j → IsUnit (x i - x j))
    (I : Ideal A) (hv : ∀ j, val (x j) b ∈ I)
    (i) : b i ∈ I := by
  obtain ⟨u,hu⟩ := unit_v x hs
  have h := I.sum_mem (t := Finset.univ)
    (fun j _ => I.mul_mem_left ((↑(u⁻¹) : Matrix _ _ _) i j) (hv j))
  change ((↑(u⁻¹):Matrix _ _ _) *ᵥ (vandermonde x *ᵥ b)) i ∈ I at h
  rwa [← hu, mulVec_mulVec, Units.inv_mul, one_mulVec] at h

private lemma val_scale (x : A) (b : Fin d → A) (t : A) :
    val x (fun i => t * b i) = t * val x b := by
  unfold val
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)

private def solves {n} (x z y : Fin n → A) (d : ℕ) : Ideal A where
  carrier := {s | ∃ c : Fin d → A, ∀ i, z i ∣ s * y i - val (x i) c}
  zero_mem' := ⟨0, by simp [val]⟩
  add_mem' := by
    rintro s t ⟨b,hb⟩ ⟨c,hc⟩
    refine ⟨b+c,fun i => ?_⟩
    rw [add_mul, show val (x i) (b+c) = val (x i) b + val (x i) c by
      simp only [val, Pi.add_apply, mul_add, Finset.sum_add_distrib],
      add_sub_add_comm]
    exact dvd_add (hb i) (hc i)
  smul_mem' := by
    rintro t s ⟨b,hb⟩
    refine ⟨fun i => t * b i, fun i => ?_⟩
    rw [val_scale, smul_eq_mul, mul_assoc, ← mul_sub]
    exact dvd_mul_of_dvd_right (hb i) _

private lemma interp (b : Fin d → A) (hb : Ideal.span (Set.range b) = ⊤)
    {n : ℕ} (hn : d ≤ n) (x : Fin n → A)
    (hs : ∀ i j, i ≠ j → IsUnit (x i - x j)) (m : ℕ) (y : Fin n → A) :
    ∃ c : Fin d → A, ∀ i, val (x i) b ^ m ∣ y i - val (x i) c := by
  induction n,hn using Nat.le_induction with
  | base =>
    obtain ⟨c,rfl⟩ := (mulVec_surjective_iff_isUnit.mpr (unit_v x hs)) y
    exact ⟨c,fun i => by change _ ∣ val (x i) c - _; simp⟩
  | succ n hn ih =>
    let z i := val (x i) b ^ m
    let I := solves x z y d
    have hi (i) : z i ∈ I := by
      obtain ⟨c,hc⟩ := ih (fun j => x (i.succAbove j))
        (fun _ _ h => hs _ _ (Fin.succAbove_right_injective.ne h))
        (fun j => y (i.succAbove j))
      refine ⟨fun j => z i * c j, fun j => ?_⟩
      rw [val_scale, ← mul_sub]
      by_cases h : j = i
      · exact h ▸ dvd_mul_right _ _
      obtain ⟨l,rfl⟩ : j ∈ Set.range i.succAbove := by rw [Fin.range_succAbove]; exact h
      exact dvd_mul_of_dvd_right (hc l) _
    have htop : I = ⊤ := by
      by_contra h
      obtain ⟨M,hM,hIM⟩ := Ideal.exists_le_maximal I h
      let e := Fin.castLE (show d ≤ n+1 by omega)
      apply hM.ne_top
      refine top_unique ?_
      rw [← hb]
      exact Ideal.span_le.mpr (Set.range_subset_iff.mpr
        (val_span (x ∘ e) b (fun _ _ hij => hs _ _ (Fin.castLE_injective _ |>.ne hij))
          M (fun j => hM.isPrime.mem_of_pow_mem m (hIM (hi _)))))
    obtain ⟨c,hc⟩ : 1 ∈ I := by rw [htop]; trivial
    exact ⟨c,fun i => by simpa using hc i⟩

/-- Interpolation with residue freedom at a primitive polynomial. -/
public lemma interpolate_power (b : Fin d → A) (hb : Ideal.span (Set.range b) = ⊤)
    {n : ℕ} (hn : d ≤ n) (x : Fin n → A)
    (hs : ∀ i j, i ≠ j → IsUnit (x i - x j)) (m : ℕ) :
    ∃ c : Fin d → Fin n → A, ∃ r : Fin n → Fin n → A, ∀ i j,
      (if i = j then 1 else 0) - ∑ l, x i ^ l.val * c l j =
      (∑ l, x i ^ l.val * b l) ^ m * r i j := by
  choose c hc using fun j => interp b hb hn x hs m (fun i => if i=j then 1 else 0)
  choose r hr using fun i j => dvd_def.mp (hc j i)
  exact ⟨fun l j => c j l,r,hr⟩

/-- The low-rank decomposition. Let `A` be commutative (the algebra
whose elements are made strict by the same multiplier `g`). We embed
into some ambient ring and assume divisions `yᵢ` of `g` by the respective
values of `z` to any fixed power. The diagonal of the `yᵢ` is, modulo
`g A`, of rank at most d.
-/
public lemma diagonal_low_rank {B : Type} [Ring B] (f : A →+* B)
    (b : Fin d → A) (hb : Ideal.span (Set.range b) = ⊤)
    {n : ℕ} (hn : d ≤ n) (x : Fin n → A)
    (hs : ∀ i j, i ≠ j → IsUnit (x i - x j)) (m : ℕ)
    (y : Fin n → B) (g : B)
    (hy : ∀ i, y i * f ((∑ l, x i ^ l.val * b l) ^ m) = g) :
    ∃ a : Fin n → Fin d → B, ∃ c : Fin d → Fin n → B,
      ∀ i j, ∃ r : A,
        (if i = j then y i else 0) - ∑ l, a i l * c l j = g * f r := by
  obtain ⟨c,r,h⟩ := interpolate_power b hb hn x hs m
  refine ⟨fun i l => y i * f (x i ^ l.val),fun l j => f (c l j),fun i j => ⟨r i j,?_⟩⟩
  simp_rw [mul_assoc, ← map_mul, ← Finset.mul_sum, ← map_sum]
  rw [show (if i=j then y i else 0) = y i * f (if i=j then 1 else 0) by split <;> simp,
    ← mul_sub, ← map_sub, h, map_mul, ← mul_assoc, hy]

section Sparse

variable {I : Type*} (d : ℕ) (t : I → ℝ)
  (h : ∀ n, d ≤ n → ∀ s : Fin n → I, Function.Injective s → ∑ i, t (s i) ≤ d)
include h

public lemma finite_above {r : ℝ} (hr : 0 < r) : {i | r ≤ t i}.Finite := by
  by_contra hfin
  let e := Set.Infinite.natEmbedding _ hfin
  obtain ⟨n,hn⟩ := exists_nat_gt ((d:ℝ)/r)
  let s (i : Fin (n+d)) := (e i.val).val
  have hu := h _ (Nat.le_add_left d n) s
    (Subtype.val_injective.comp (e.injective.comp Fin.val_injective))
  refine (show (d:ℝ) < d from lt_of_lt_of_le ?_ hu).false
  calc
    (d:ℝ) < n * r := (div_lt_iff₀ hr).mp hn
    _ ≤ (n+d : ℕ) * r := mul_le_mul_of_nonneg_right (by simp) hr.le
    _ = ∑ _ : Fin (n+d), r := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => (e i.val).property)

public lemma sparse_positive : {i | 0 < t i}.Countable :=
  (Set.countable_iUnion (fun n : ℕ =>
    (finite_above d t h (r := 1 / ((n:ℝ)+1)) (by positivity)).countable)).mono
    (fun i (hi : 0 < t i) =>
      let ⟨n,hn⟩ := exists_nat_one_div_lt hi
      Set.mem_iUnion.mpr ⟨n,hn.le⟩)

public lemma nonpos_of_const [Infinite I] (i) (hc : ∀ j, t i = t j) : t i ≤ 0 := by
  by_contra! hi
  exact Set.infinite_univ ((finite_above d t h hi).subset (fun j _ => (hc j).le))

end Sparse
