module
public import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Lab
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsLength
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Equal cells and MDS codes
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C08.Approx

namespace Codes

open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}

private abbrev Mat (I : Type) := Matrix I I ℚ

private def cell (i : I) : Mat I := Matrix.single i i 1


private lemma cells_meas : CompleteOrthogonalIdempotents (cell (I := I)) :=
  ⟨⟨fun i => show cell i * cell i = cell i by
      rw [cell, Matrix.single_mul_single_same, one_mul],
      fun _ _ h => Matrix.single_mul_single_of_ne _ _ _ _ h _⟩,
    Matrix.sum_single_one⟩

private def block (s : Finset I) := ∑ i ∈ s, cell i

private lemma block_mul (s : Finset I) (M : Mat I) (i j) :
    (block s * M) i j = if i ∈ s then M i j else 0 := by
  rw [block, sum_mul, Matrix.sum_apply]
  have h (k) : (cell k * M) i j = if k = i then M i j else 0 := by
    by_cases e : k = i <;> simp [cell,Matrix.mul_apply,Matrix.single,e]
  simp_rw [h]
  simp

private def pick (e : Fin b ↪ I) : Matrix (Fin b) I ℚ :=
  Matrix.of (fun k i => if e k = i then 1 else 0)

private lemma pick_mul (e : Fin b ↪ I) {J : Type} (M : Matrix I J ℚ) (k j) :
    (pick e * M) k j = M (e k) j := by
  simp [pick, Matrix.mul_apply]

private lemma decode (x : I ↪ ℚ) (s : Finset I) (card : s.card = b) :
    let V : Matrix I (Fin b) ℚ := Matrix.of fun i j => x i ^ j.val
    ∃ Q : Matrix (Fin b) I ℚ, Q * V = 1 ∧
      let c := V * Q
      c * block s = c ∧ block s * c = block s := by
  intro V
  let p := Fintype.equivFinOfCardEq (α := ↥s) (by simpa using card)
  let e := p.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let M := pick e * V

  have mv : M = Matrix.vandermonde (x ∘ e) := by
    ext k j; exact pick_mul e V k j
  have unit : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr (mv.symm ▸ Matrix.det_vandermonde_ne_zero_iff.mpr
      (x.injective.comp e.injective))
  have pick_one (k j) : (1 : Mat I) (e k) j = pick e k j := by
    rw [Matrix.one_apply]; rfl
  have bs (i j) : block s i j = if i ∈ s then (1 : Mat I) i j else 0 := by
    simpa using block_mul s 1 i j
  have support : pick e * block s = pick e := by
    ext k j
    rw [pick_mul, bs, ite_eq_left (show e k ∈ s from (p.symm k).2), pick_one]
  refine ⟨M⁻¹ * pick e, by rw [Matrix.mul_assoc]; exact Matrix.nonsing_inv_mul M unit,
    by rw [Matrix.mul_assoc, Matrix.mul_assoc _ _ (block s), support], ?_⟩
  have k : pick e * (V * (M⁻¹ * pick e)) = pick e := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M unit, Matrix.one_mul]
  ext i j
  rw [block_mul, bs]
  split
  · rename_i h
    obtain ⟨t,ht⟩ := p.symm.surjective ⟨i,h⟩
    rw [← show e t = i from congrArg Subtype.val ht, ← pick_mul e (V * (M⁻¹ * pick e)), k, pick_one]
  · rfl

variable {R : Type*} [Ring R] [Lab R] (p : Mat I →+* R)

private lemma rank_block (s : Finset I) :
    rk (p (block s)) = ∑ i ∈ s, rk (p (cell i)) := by
  rw [block, map_sum]
  simpa using rk_sum_blocks s (cells_meas.map p).toOrthogonalIdempotents
    (fun _ => 1) (fun _ => Commute.one_right _)

private lemma rank_cell (i) : rk (p (cell i)) = (Fintype.card I : ℝ)⁻¹ := by
  have le (j k) : rk (p (cell j)) ≤ rk (p (cell k)) := by
    have e : cell j = Matrix.single j k 1 * cell k * Matrix.single k j 1 := by
      simp [cell, Matrix.single_mul_single_same]
    rw [e, map_mul, map_mul]
    exact (Lab.mul_le_l ..).trans (Lab.mul_le_r ..)
  have t := rank_block p univ
  rw [block, cells_meas.complete, map_one, Lab.rk_one,
    sum_congr rfl (fun j _ => le_antisymm (le j i) (le i j)),
    sum_const, card_univ, nsmul_eq_mul] at t
  exact eq_inv_of_mul_eq_one_right t.symm

private def cells (k : ℕ) (h : ∀ m, On {k} (p m)) : Cells R I k :=
  ⟨_, cells_meas.map p, fun _ => h _, rank_cell p⟩

private lemma code {t : ℕ} (p : Mat (Fin t) →+* R) (k : ℕ)
    (h : ∀ m, On {k} (p m)) (le : b ≤ t) : Nonempty (Code R t b k) := by
  let x : Fin t ↪ ℚ := ⟨fun i => i.val, fun _ _ e => Fin.ext (Nat.cast_injective e)⟩
  obtain ⟨s, -, card⟩ := exists_subset_card_eq (by simpa using le : b ≤ (univ : Finset (Fin t)).card)
  let V : Matrix (Fin t) (Fin b) ℚ := Matrix.of fun i j => x i ^ j.val
  obtain ⟨Q, q, cp, pc⟩ := decode x s card
  let C := V * Q
  change C * _ = C at cp
  change _ * C = _ at pc
  change Q * V = 1 at q
  refine ⟨cells p k h, p C, h C, IsIdempotentElem.map ?_ p, ?_, ?_⟩
  · unfold IsIdempotentElem C
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, q, Matrix.one_mul]
  · trans rk (p (block s))
    · apply le_antisymm
      · rw [← cp, map_mul]; exact Lab.mul_le_r ..
      · rw [← pc, map_mul]; exact Lab.mul_le_r ..
    rw [rank_block]
    simp [rank_cell,card,div_eq_mul_inv]
  · intro u hu f cf hf
    obtain ⟨w, sub, cw⟩ := exists_subset_card_eq hu
    obtain ⟨P, r, dp, -⟩ := decode x w cw
    change P * V = 1 at r
    let D := V * P
    change D * _ = D at dp
    have dc : D * C = C := by
      unfold D C
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, r, Matrix.one_mul]
    have df : p D * f = f := by
      calc
        _ = p D * (p C * f) := by rw [cf]
        _ = _ := by rw [← mul_assoc, ← map_mul, dc, cf]
    have z : p (block w) * f = 0 := by
      rw [block, map_sum, sum_mul]
      exact sum_eq_zero fun j hj => hf j (sub hj)
    rw [← df, ← dp, map_mul, mul_assoc, z, mul_zero]

end Codes


open Split Sheet Ob Arr OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {C : Sheet} [C.Tensor] [C.Length] [C.Rectangle]

private def stackRing (X : C.Ob) (I : Type) [Fintype I] [DecidableEq I] :
    Matrix I I X.End →+* (X.cols I).End where
  toFun M := ⟨X.opMat M, X.opMat_on _⟩
  map_one' := Hom.ext (X.opMat_one)
  map_mul' M N := Hom.ext (X.opMat_mul M N)
  map_zero' := Hom.ext (Stack.opMat_zero ..)
  map_add' _ _ := Hom.ext (Stack.opMat_add ..)

variable [C.Ab] [C.FlatRects] [C.ProductLength] [C.Ranked] [Ready C]

private lemma matrix (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (i : ℕ) :
    ∃ p : Matrix I I ℚ →+* Cyl C, ∀ m, Lab.On {i} (p m) := by
  let X := (1 : C.Ob)
  obtain ⟨h⟩ := (Ready.rational (C := C))
  have pos : 0 < (X.cols I).rk := by
    rw [rk_cols, rk_one, mul_one]
    exact Nat.cast_pos.mpr Nat.card_pos
  let v := Word.single (C := C) ⟨i, 0, X.cols I, pos⟩
  exact ⟨v.cyl.comp ((stackRing X I).comp h.mapMatrix),
    fun _ => v.on_cyl (by simp [v, Word.colors]) _⟩

public instance : HasCodes (Cyl C) where
  cells I _ _ i := by
    obtain ⟨p,h⟩ := matrix (C := C) I i
    exact ⟨Codes.cells p i h⟩
  code {t _} i pos le := by
    let : NeZero t := ⟨pos.ne'⟩
    obtain ⟨p,h⟩ := matrix (C := C) (Fin t) i
    exact Codes.code p i h le

end OAI.NumberTheory.BSD.RADCOM.C08.Approx
