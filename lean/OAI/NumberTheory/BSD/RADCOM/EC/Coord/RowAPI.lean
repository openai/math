module

public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Rows
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowSpec
-- Access proofs about our choices.
import all OAI.NumberTheory.BSD.RADCOM.EC.Coord.Rows

/-! # API for global jet rows

Also the scalar-splitting service.
-/

public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open scoped Matrix

namespace Curve
variable (E : Curve) (F : NF) (P : E.Point KB) (S : Finset Nat.Primes) (n : ℕ)

/-- Default rows use field of definition. -/
theorem adapt_def (n : ℕ) (P : E.Point KB) :
    E.adapt n P = E.jetRows (E.pointField P) P ∅ n := by
  unfold adapt
  rfl

theorem adapt_field {F : NF} {P : E.Point KB} (hp : P ∈ E.rational F) (i j) :
    E.adapt n P i j ∈ F :=
  E.pointField_le.mpr hp (E.jetRows_field ..)

theorem jetRows_int : E.JetRowsInt F S (E.jetRows F P S n) :=
  E.picked_int ..

theorem jetRows_det_abs {p} (hp : E.Good p) (hS : p ∈ S) (v : Abs (some p)) :
    v.abs (E.jetRows F P S n).det = 1 :=
  (E.jetRows_int ..).det_abs hp hS v

variable [JetRowThm]
variable {F P}

theorem jetRows_flag (hp : P ∈ E.rational F) :
    E.JetRowsFlag P (E.jetRows F P S n) :=
  (E.picked_spec F P S n hp).1

theorem adapt_flag (P : E.Point KB) : E.JetRowsFlag P (E.adapt n P) :=
  E.jetRows_flag _ _ (E.rational_pointField _)

theorem jetRows_van (hp : P ∈ E.rational F) {k : ℕ} (hk : k < n) (x) :
    cutRows k (E.jetRows F P S n) *ᵥ x = 0 ↔ E.Van P.toProj k (E.bandSec KB n x) :=
  (E.jetRows_flag S n hp).van hk x

theorem adapt_van (P : E.Point KB) {k : ℕ} (hk : k < n) (x) :
    cutRows k (E.adapt n P) *ᵥ x = 0 ↔ E.Van P.toProj k (E.bandSec KB n x) :=
  (E.adapt_flag n P).van hk x

/-- Use `.bound` and `.peak` on this for the estimates. -/
theorem jetRows_arch (hp : P ∈ E.rational F) :
    E.JetRowsArch P E.jetC (E.jetD F S) (E.jetRows F P S n) :=
  (E.picked_spec F P S n hp).2

theorem adapt_arch (P : E.Point KB) :
    E.JetRowsArch P E.jetC (E.jetD (E.pointField P) ∅) (E.adapt n P) :=
  E.jetRows_arch _ _ (E.rational_pointField _)

end Curve

section Flag
open Matrix
variable {n : ℕ} {J K : Matrix (Fin n) (Fin n) KB}

theorem cutRowsLarge (h : IsUnit J) (x) {k} (hk : n ≤ k) :
    cutRows k J *ᵥ x = 0 ↔ x = 0 := by
  constructor
  · rw [cutRows_mulVec_zero_iff]
    intro hx
    apply mulVec_injective_of_isUnit h
    rw [mulVec_zero]
    exact funext fun i => hx i (i.isLt.trans_le hk)
  · rintro rfl
    rw [mulVec_zero]

/-- Columns of inverse annihilated by prefixes. -/
theorem cutRowsInv (h : IsUnit J) (j : Fin n) {k} (hk : k ≤ j.val) :
    cutRows k J *ᵥ (J⁻¹ *ᵥ Pi.single j 1) = 0 := by
  rw [cutRows_mulVec_zero_iff]
  intro i hi
  rw [mulVec_mulVec, mul_nonsing_inv J ((isUnit_iff_isUnit_det _).mp h),
    one_mulVec, Pi.single_eq_of_ne (show i ≠ j from Fin.ne_of_lt (hi.trans_le hk))]

namespace Curve.JetRowsFlag
variable {E : Curve} {P : E.Point KB}

theorem cut_iff (hJ : E.JetRowsFlag P J) (hK : E.JetRowsFlag P K) (k : ℕ) (x) :
    cutRows k J *ᵥ x = 0 ↔ cutRows k K *ᵥ x = 0 := by
  obtain hk|hk := lt_or_ge k n
  · rw [hJ.van hk, hK.van hk]
  · rw [cutRowsLarge hJ.unit x hk, cutRowsLarge hK.unit x hk]

theorem triangular (hJ : E.JetRowsFlag P J) (hK : E.JetRowsFlag P K)
    {i j : Fin n} (h : i < j) : (J * K⁻¹) i j = 0 := by
  have t := (hK.cut_iff hJ _ _).mp (cutRowsInv hK.unit j le_rfl)
  rw [cutRows_mulVec_zero_iff, mulVec_mulVec, mulVec_single_one] at t
  exact t i h

end Curve.JetRowsFlag
end Flag

/-- Splitting raw scalar z through the prefix of length k. -/
structure PrefixSplit {n : ℕ} (J : Matrix (Fin n) (Fin n) KB)
    (k : ℕ) (z : KB) (M : Matrix (Fin n) (Fin n) KB) : Prop where
  kills {x} (h : cutRows k J *ᵥ x = 0) : M *ᵥ x = 0
  left : cutRows k J * M = z • cutRows k J

class RowSplitThm : Prop where
  splits (E : Curve) {F : NF} {P : E.Point KB} (hp : P ∈ E.rational F) {t : ℝ} (ht : t < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n k : ℕ}, k ≤ t * (n : ℝ) → ∀ {z : KB}, z ∈ F → IsIntegral ℤ z →
      ∃ M : Matrix (Fin n) (Fin n) KB, PrefixSplit (E.adapt n P) k z M ∧
        (∀ i j, M i j ∈ F) ∧ (∀ i j, IsIntegral ℤ (M i j)) ∧
        (∀ (v : Abs none) i j, v.abs (M i j) ≤ v.abs z + Real.exp (C*n))

namespace PrefixSplit

open Matrix

variable {n k : ℕ} {J K M : Matrix (Fin n) (Fin n) KB} {z : KB}

theorem left_sub (h : PrefixSplit J k z M) (x) :
    cutRows k J *ᵥ (M *ᵥ x - z • x) = 0 := by
  rw [mulVec_sub, mulVec_mulVec, h.left, smul_mulVec, mulVec_smul, sub_self]

theorem change (h : PrefixSplit J k z M)
    (hJK : ∀ x, cutRows k J *ᵥ x = 0 ↔ cutRows k K *ᵥ x = 0) :
    PrefixSplit K k z M where
  kills hx := h.kills ((hJK _).mpr hx)
  left := by
    ext i j
    have t := (hJK _).mp (h.left_sub (Pi.single j 1))
    rw [mulVec_sub, sub_eq_zero, mulVec_mulVec, mulVec_smul, ← smul_mulVec,
      mulVec_single_one, mulVec_single_one] at t
    exact congrFun t i

/-- In J-coordinates, columns with indices ≥ k vanish. -/
theorem right (h : PrefixSplit J k z M) (hJ : IsUnit J)
    {j : Fin n} (hj : k ≤ j.val) (i) : (M * J⁻¹) i j = 0 := by
  have t := h.kills (cutRowsInv hJ j hj)
  rw [mulVec_mulVec, mulVec_single_one] at t
  exact congrFun t i

/-- In J-coordinates, left action rows with indices < k act by z. -/
theorem left_row (h : PrefixSplit J k z M) {i : Fin n} (hi : i.val < k) (j) :
    (J * M) i j = z * J i j := by
  have t := h.left
  rw [cutRows_mul] at t
  have e := congrFun (congrFun t ⟨i.val,hi⟩) j
  rw [Matrix.smul_apply, cutRows_apply_lt (k := k) _ ⟨i.val,hi⟩ _ i.isLt,
    cutRows_apply_lt (k := k) _ ⟨i.val,hi⟩ _ i.isLt] at e
  exact e

end PrefixSplit

/-- Proper jet length stacked rows surjective. See also Local (#24) for the
strengthening over good model. -/
class RowStackThm : Prop where
  surjective {ι : Type*} [Fintype ι] {E : Curve} {P : ι → E.Point KB} (hp : Function.Injective P)
    {n : ℕ} {J : ι → Matrix (Fin n) (Fin n) KB} (hJ : ∀ i, E.JetRowsFlag (P i) (J i))
    {k : ι → ℕ} (hk : ∑ i, k i < n) :
    Function.Surjective (stackRows k J).mulVec

universe u

theorem stackRows_right [RowStackThm.{u}] {ι : Type u} [Fintype ι] [DecidableEq ι]
    {E : Curve} {P : ι → E.Point KB} (hp : Function.Injective P)
    {n : ℕ} {J : ι → Matrix (Fin n) (Fin n) KB} (hJ : ∀ i, E.JetRowsFlag (P i) (J i))
    {k : ι → ℕ} (hk : ∑ i, k i < n) :
    ∃ B : Matrix (Fin n) ((i : ι) × Fin (k i)) KB, stackRows k J * B = 1 := by
  choose x hx using fun j => RowStackThm.surjective hp hJ hk (Pi.single j 1)
  refine ⟨Matrix.of (fun i j => x j i), ?_⟩
  ext i j
  rw [Matrix.one_apply, ← Pi.single_apply]
  exact congrFun (hx j) i

end OAI.NumberTheory.BSD.RADCOM
