module

public import Mathlib.Algebra.Central.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-!
# P9 Schur index corollary: splitting

A matrix algebra over a finite-dimensional central division algebra, splits over
algebraically closed extensions. For this we give the standard argument that
base change preserves simplicity in the central case.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Poly.Schur

open Module TensorProduct

variable {B K : Type} [Field B] [Field K] [Algebra B K]

section Coordinates

variable {A : Type} [Ring A] [Algebra B A]
  {ι : Type} [DecidableEq ι] (b : Basis ι B K)

local notation "c" => equivFinsuppOfBasisLeft (N := A) b

lemma coord_left (a : A) (x : K ⊗[B] A) (i) :
    c ((1 ⊗ₜ[B] a) * x) i = a * c x i := by
  induction x with
  | add _ _ h g => simp only [mul_add, map_add, Finsupp.add_apply, h, g]
  | tmul _ _ =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      equivFinsuppOfBasisLeft_apply_tmul_apply, equivFinsuppOfBasisLeft_apply_tmul_apply,
      mul_smul_comm]

lemma coord_right (a : A) (x : K ⊗[B] A) (i) :
    c (x * (1 ⊗ₜ[B] a)) i = c x i * a := by
  induction x with
  | add _ _ h g => simp only [add_mul, map_add, Finsupp.add_apply, h, g]
  | tmul _ _ =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      equivFinsuppOfBasisLeft_apply_tmul_apply, equivFinsuppOfBasisLeft_apply_tmul_apply,
      smul_mul_assoc]

variable (I : TwoSidedIdeal (K ⊗[B] A))

-- The possible i-components under a support restriction form a two-sided ideal.
lemma normalize [IsSimpleRing A] {x} (hx : x ∈ I) (i) (hi : c x i ≠ 0) :
    ∃ y ∈ I, c y i = 1 ∧ ∀ j, c x j = 0 → c y j = 0 := by
  let S := {a | ∃ y ∈ I, c y i = a ∧ ∀ j, c x j = 0 → c y j = 0}
  let J := TwoSidedIdeal.mk' S ⟨0, I.zero_mem, by simp⟩
    (by
      rintro _ _ ⟨y, hy, rfl, hy'⟩ ⟨z, hz, rfl, hz'⟩
      exact ⟨_, I.add_mem hy hz, by simp, fun j h => by simp [hy' j h, hz' j h]⟩)
    (by
      rintro _ ⟨y, hy, rfl, hy'⟩
      exact ⟨_, I.neg_mem hy, by simp, fun j h => by simp [hy' j h]⟩)
    (by
      rintro a _ ⟨y, hy, rfl, hy'⟩
      exact ⟨_, I.mul_mem_left _ _ hy, coord_left _ a _ _,
        fun j h => by rw [coord_left, hy' j h, mul_zero]⟩)
    (by
      rintro _ a ⟨y, hy, rfl, hy'⟩
      exact ⟨_, I.mul_mem_right _ _ hy, coord_right _ a _ _,
        fun j h => by rw [coord_right, hy' j h, zero_mul]⟩)
  have : c x i ∈ J := (TwoSidedIdeal.mem_mk' ..).mpr ⟨x, hx, rfl, fun _ => id⟩
  change 1 ∈ S
  exact (TwoSidedIdeal.mem_mk' ..).mp (IsSimpleRing.one_mem_of_ne_zero_mem J hi this)

-- Commute a suitably normalized element of minimal support against A.
lemma central_coefficients [IsSimpleRing A] (hne : I ≠ ⊥) :
    ∃ y ∈ I, y ≠ 0 ∧ ∀ j, c y j ∈ Subalgebra.center B A := by
  obtain ⟨x, ⟨hx, hx0⟩, hmin⟩ :=
    (measure fun x => (c x).support.card).wf.has_min {x | x ∈ I ∧ x ≠ 0}
      (SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hne))
  have hc : c x ≠ 0 := by simpa using (c).injective.ne hx0
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hc
  obtain ⟨y, hy, hyi, hsupp⟩ := normalize b I hx i (Finsupp.mem_support_iff.mp hi)
  refine ⟨y, hy, by rintro rfl; simp at hyi, fun j => Subalgebra.mem_center_iff.mpr fun a => ?_⟩
  let z := (1 ⊗ₜ[B] a) * y - y * (1 ⊗ₜ[B] a)
  have hz : z ∈ I := I.sub_mem (I.mul_mem_left _ _ hy) (I.mul_mem_right _ _ hy)
  have comp (l) : c z l = a * c y l - c y l * a := by
    unfold z
    rw [map_sub, Finsupp.sub_apply, coord_left, coord_right]
  have hz0 : z = 0 := by
    by_contra h
    apply hmin z ⟨hz, h⟩
    refine Finset.card_lt_card ⟨fun l => not_imp_not.mp ?_, fun hi' => ?_⟩
    · rw [Finsupp.notMem_support_iff, Finsupp.notMem_support_iff, comp]
      intro h'
      rw [hsupp _ h', mul_zero, zero_mul, sub_self]
    · exact (Finsupp.mem_support_iff.mp (hi' hi)) (by rw [comp, hyi, mul_one, one_mul, sub_self])
  rw [← sub_eq_zero, ← comp, hz0, map_zero, Finsupp.zero_apply]

-- Thus the ideal contains a nonzero scalar.
include b in
lemma eq_top [IsSimpleRing A] [Algebra.IsCentral B A] (hne : I ≠ ⊥) : I = ⊤ := by
  obtain ⟨y, hy, hy0, hc⟩ := central_coefficients b I hne
  choose r hr using fun j => (Algebra.IsCentral.mem_center_iff B).mp (hc j)
  let t := ∑ j ∈ (c y).support, r j • b j
  let f := algebraMap K (K ⊗[B] A)
  have e : f t = y := by
    refine Eq.trans ?_ ((c).symm_apply_apply y)
    unfold t
    rw [map_sum, equivFinsuppOfBasisLeft_symm_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply, smul_tmul,
      hr j, ← Algebra.algebraMap_eq_smul_one]
  have ht : t ≠ 0 := fun h => hy0 (by rw [← e, h, map_zero])
  rw [← I.one_mem_iff, ← f.map_one, ← inv_mul_cancel₀ ht, map_mul, e]
  exact I.mul_mem_left _ _ hy

end Coordinates

public abbrev Mat (n : ℕ) (A : Type) := Matrix (Fin n) (Fin n) A

section Simple

variable (B K) (A : Type) [Ring A] [Algebra B A] [IsSimpleRing A] [Algebra.IsCentral B A]

lemma simple : IsSimpleRing (K ⊗[B] A) := by
  classical
  exact IsSimpleRing.of_eq_bot_or_eq_top
    fun I => or_iff_not_imp_left.mpr (eq_top (Module.Free.chooseBasis B K) I)

lemma split [IsAlgClosed K] [FiniteDimensional B A] :
    ∃ n : ℕ, 0 < n ∧ finrank B A = n * n ∧ Nonempty ((K ⊗[B] A) ≃ₐ[K] Mat n K) := by
  have := simple B K A
  obtain ⟨n, hn, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed K (K ⊗[B] A)
  refine ⟨n, NeZero.pos _, ?_, ⟨e⟩⟩
  have h := e.toLinearEquiv.finrank_eq
  rwa [finrank_baseChange, finrank_matrix, Fintype.card_fin, finrank_self, mul_one] at h

end Simple

variable (B) (Δ : Type) [DivisionRing Δ] [Algebra B Δ]

@[expose] public def index : ℕ := Nat.sqrt (finrank B Δ)

variable (K) [IsAlgClosed K] [Algebra.IsCentral B Δ] [FiniteDimensional B Δ]

public lemma splitting (t : ℕ) [NeZero t] :
    0 < index B Δ ∧ finrank B Δ = index B Δ ^ 2 ∧
    Nonempty ((K ⊗[B] Mat t Δ) ≃ₐ[K] Mat (t * index B Δ) K) := by
  obtain ⟨d, hd, hr, _⟩ := split B K Δ
  have he : index B Δ = d := by rw [index, hr, Nat.sqrt_eq]
  rw [he, hr, sq]
  refine ⟨hd, rfl, ?_⟩
  obtain ⟨n, _, hn, hs⟩ := split B K (Mat t Δ)
  rw [finrank_matrix, Fintype.card_fin, hr, mul_mul_mul_comm t t d d] at hn
  have h : t * d = n := by rw [← Nat.sqrt_eq (t * d), hn, Nat.sqrt_eq]
  rwa [h]

end OAI.NumberTheory.Langlands.BlochKato.Poly.Schur
