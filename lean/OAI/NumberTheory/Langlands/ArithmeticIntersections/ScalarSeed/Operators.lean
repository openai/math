module

public import OAI.NumberTheory.Langlands.LengthRanked
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import OAI.NumberTheory.Langlands.MatIso.ArrayMat
public import OAI.Combinatorics.Langlands.Crossing.TwoOrders
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Matrix identity to a small interval

Use a single gate packing both block matrices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed

open Combinatorics.Langlands

open scoped Ac Kronecker
open bipro

variable {I M H J : Type} [Fintype I] [Fintype M] [Fintype H]

/-- Two-orders identity after substitution and packing. -/
def Bridge [DecidableEq I]
    (w : J → Matrix I I ℚ) (M : Type) [Fintype M] [DecidableEq M]
    (g : MatIso (H × I) (H × I)) : Prop :=
  let e : Matrix I I ℚ := 1
  ∃ (i : Matrix H M ℚ) (p : Matrix M H ℚ),
    ∀ j, ∃ (B : Matrix M H ℚ) (D : Matrix H M ℚ),
      (1 : Matrix M M ℚ) ⊗ₖ w j =
        (B ⊗ₖ e) * g.mat * (i ⊗ₖ e) + (p ⊗ₖ e) * g.mat * (D ⊗ₖ e)

section
open Matrix

private theorem perturb [DecidableEq I] (s : Matrix I I ℚ) :
    ∃ (g : MatIso I I) (t : ℚ), g.mat = t • 1 + s := by
  obtain ⟨t, ht⟩ := (finite_spectrum (-s)).exists_notMem
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one, sub_neg_eq_add] at ht
  obtain ⟨u, hu⟩ := ht
  exact ⟨MatIso.ofInverse _ _ u.val_inv u.inv_val, t, hu⟩

theorem exists_bridge [DecidableEq I] [DecidableEq J] [Fintype J] {m n : ℕ}
    (f : Crossing.Factors ℚ J m n n) (w : J → Matrix I I ℚ) :
    ∃ g, Bridge (H := Fin m ⊕ Fin n) w (Fin m) g := by
  let i : Matrix (Fin m ⊕ Fin n) (Fin m) ℚ := fromRows 1 0
  let p : Matrix (Fin m) (Fin m ⊕ Fin n) ℚ := fromCols 1 0
  let A (l : J) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℚ := fromBlocks 0 (f.a' l) (f.a l) 0
  obtain ⟨g, t, hg⟩ := perturb (∑ l, A l ⊗ₖ w l)
  refine ⟨g, i, p, ?_⟩
  intro j
  let B : Matrix (Fin m) (Fin m ⊕ Fin n) ℚ := fromCols 0 (f.b j)
  let D : Matrix (Fin m ⊕ Fin n) (Fin m) ℚ := fromRows 0 (f.b' j)
  refine ⟨B,D, ?_⟩
  have h l : B * A l * i + p * A l * D = if l = j then 1 else 0 := by
    simpa [B,A,i,p,D,fromCols_mul_fromBlocks,fromCols_mul_fromRows] using f.identity l j
  have hi : B * i = 0 := by simp [i,B,fromCols_mul_fromRows]
  have hp : p * D = 0 := by simp [p,D,fromCols_mul_fromRows]
  rw [hg]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← mul_kronecker_mul, hi, hp,
    zero_kronecker, smul_zero, zero_add, Matrix.one_mul]
  rw [← Finset.sum_add_distrib]
  simp only [← add_kronecker, h]
  rw [Finset.sum_eq_single j] <;> simp +contextual

end

variable {C : Ac} [Abel C] [QLinear C] {E : C}

private theorem left [DecidableEq I] (U : Sb (copies I E)) (A : Matrix H M ℚ) :
    (scalar E (A ⊗ₖ (1 : Matrix I I ℚ))).Sends (U.replicate M) (U.replicate H) := by
  intro x
  rw [← tuple_eta x]
  generalize (fun i => (proj _ i).act x) = y
  rw [scalar_tuple, Sb.mem_replicate, Sb.mem_replicate]
  intro hy h
  have : ∑ m, A h m • tuple (fun i => y (m, i)) ∈ U := by
    rw [← Sb.proj_eq_zero, Mor.map_sum]
    exact Finset.sum_eq_zero (fun m _ => Sb.proj_eq_zero.mpr (U.qsmul_mem _ (hy m)))
  refine Eq.mpr (congrArg (· ∈ U) (el_ext ?_)) this
  intro i
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Mor.map_sum,
    ite_smul]

private theorem right [DecidableEq M] (w : Matrix I I ℚ) {L V : Sb (copies (M × I) E)}
    (h : (scalar E ((1 : Matrix M M ℚ) ⊗ₖ w)).Sends L V) :
    (scalar (copies M E) w).Sends (L.group (Equiv.prodComm M I)) (V.group (Equiv.prodComm M I)) := by
  intro x
  obtain ⟨y,rfl⟩ : ∃ y : I → M → El E, tuple (fun i => tuple (y i)) = x :=
    ⟨fun i m => (proj _ m).act ((proj _ i).act x), by simp⟩
  rw [Sb.mem_group, scalar_tuple]
  have hh i : ∑ j, w i j • tuple (y j) = tuple (fun m => ∑ j, w i j • y j m) :=
    el_ext (fun m => by simp [Mor.map_sum])
  simp only [hh, Sb.mem_group]
  intro hy
  have := h hy
  simpa [scalar_tuple, Fintype.sum_prod_type_right, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_smul] using this

variable [Measured C] [DecidableEq I] [DecidableEq M]

theorem interval (U : Sb (copies I E)) {w : J → Matrix I I ℚ}
    {g : MatIso (H × I) (H × I)} (bridge : Bridge w M g) :
    ∃ L V : Sb (copies (M × I) E),
      L ≤ U.replicate M ∧ U.replicate M ≤ V ∧
      rk V - rk L ≤ 2 * dist (U.replicate H) (g.onCut (U.replicate H)) ∧
      ∀ j, (scalar (copies M E) (w j)).Sends (L.group (Equiv.prodComm M I))
        (V.group (Equiv.prodComm M I)) := by
  obtain ⟨i,p,h⟩ := bridge
  let W := U.replicate M
  let S := U.replicate H
  let e : Matrix I I ℚ := 1
  let I' := scalar E (i ⊗ₖ e)
  let P := scalar E (p ⊗ₖ e)
  let F := scalar E g.mat
  let T := F.push S
  have hI : I'.push W ≤ S := Mor.sends_iff_push.mp (left U i)
  have hP : S ≤ P.pull W := left U p
  let L := W ⊓ I'.pull (F.pull S)
  let V := P.push T ⊔ W
  refine ⟨L,V,inf_le_left,le_sup_right,?_, ?_⟩
  · have D : gap T S ≤ dist S T := by
      rw [dist_comm]
      exact gap_le_rdist T S
    rw [show g.onCut S = T from rfl, two_mul, ← sub_add_sub_cancel (rk V) (rk W) (rk L)]
    apply add_le_add
    · rw [show rk V - rk W = _ from (gap_eq (P.push T) W).symm, Mor.gap_gc]
      exact (gap_anti_right hP T).trans D
    · change gap W (I'.pull (F.pull S)) ≤ _
      rw [← Mor.gap_gc, ← Mor.gap_gc]
      exact (gap_mono_left (F.push_mono hI) S).trans D
  · intro j
    obtain ⟨B,D,hj⟩ := h j
    apply right
    rw [hj, scalar_add, scalar_mul, scalar_mul, scalar_mul, scalar_mul]
    intro x hx
    rw [Mor.add_apply, Mor.seq_apply, Mor.seq_apply, Mor.seq_apply, Mor.seq_apply]
    apply V.add_mem
    · exact (show W ≤ V from le_sup_right) (left U B hx.2)
    · refine (show P.push T ≤ V from le_sup_left) ?_
      exact Mor.sends_iff_push.mpr le_rfl (Mor.sends_iff_push.mpr le_rfl (left U D hx.1))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarSeed
