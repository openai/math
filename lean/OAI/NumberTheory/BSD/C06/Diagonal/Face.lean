module

public import OAI.NumberTheory.BSD.C06.Diagonal.Correction
public import OAI.NumberTheory.BSD.C04.Face.Cap
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned
import OAI.NumberTheory.BSD.C04.Herm.Order
import OAI.NumberTheory.BSD.C04.Herm.Basic

/-!
# Geometry of the diagonal face
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.C06.Diagonal

open Matrix Scale Pulse

variable {α β : Type} (d : Scale) (e : α ↪ β)

def Scale.bite := (1 - d.eps) * d.eps ^ 2

theorem Scale.bite_pos : 0 < d.bite :=
  mul_pos (sub_pos.mpr d.small) (sq_pos_of_ne_zero d.ne)

def diffCol (i : α) : Col (α ⊕ β) := Col.diff (.inl i) (.inr (e i))

def diffWall (i : α) := (diffCol e i).wall 0

lemma pad_diffWall {γ : Type} (f : α ⊕ β ↪ α ⊕ γ) (g : α ↪ γ)
    (h : (both e).trans f = both g) (i : α) :
    (diffWall e i).pad f = diffWall g i := by
  have h₁ : f (.inl i) = .inl i := DFunLike.congr_fun h (.inl i)
  have h₂ : f (.inr (e i)) = .inr (g i) := DFunLike.congr_fun h (.inr i)
  rw [diffWall, Wall.pad_wall, diffCol, Col.pad_diff, h₁, h₂]
  rfl

section Orthogonal
variable [Fintype α] [Fintype β] [DecidableEq α]

lemma diffCol_dot (i j : α) :
    (diffCol e i).vec ℚ ⬝ᵥ (diffCol e j).vec ℚ = if i = j then 2 else 0 := by
  classical
  simp [diffCol, Col.vec_diff, Col.vec_axis, Pi.single_apply, eq_comm]
  split <;> norm_num

lemma diffWall_dot (i j : α) :
    (diffWall e i).col.vec ℚ ⬝ᵥ (diffWall e j).col.vec ℚ =
      if i = j then 2 else 0 := by
  have p (k) : (diffWall e k).col.Parallel (diffCol e k) := Wall.col_parallel ..
  by_cases h : i = j
  · subst j
    rcases p i with hi|hi <;> simp [hi, diffCol_dot]
  · rcases p i with hi|hi <;> rcases p j with hj|hj <;> simp [hi, hj, h, diffCol_dot]

end Orthogonal

variable [Finite α] [Finite β]

lemma diffWall_indep :
    LinearIndependent ℚ (fun i => (diffWall e i).col.vec ℚ) := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  apply Fintype.linearIndependent_iff.mpr
  intro f h i
  simpa [sum_dotProduct, diffWall_dot] using congrArg (· ⬝ᵥ (diffWall e i).col.vec ℚ) h

lemma diffWall_injective : Function.Injective (diffWall e) :=
  fun _ _ h => (diffWall_indep e).injective (congrArg (fun w => w.col.vec ℚ) h)

namespace Scale

open Classical in
def face : Face (α ⊕ β) ℚ where
  thick :=
    { support := (Set.finite_range (diffWall e)).toFinset
      toFun := fun w => if w ∈ Set.range (diffWall e) then d.bite else 0
      mem_support_toFun := by simp [d.bite_pos.ne'] }
  nonneg w := by
    change 0 ≤ if w ∈ Set.range (diffWall e) then d.bite else 0
    split
    exact d.bite_pos.le
    exact le_rfl
  indep := by
    change LinearIndepOn ℚ _ ((Set.finite_range (diffWall e)).toFinset : Set (Wall (α ⊕ β)))
    rw [Set.Finite.coe_toFinset, linearIndepOn_range_iff (diffWall_injective e)]
    exact diffWall_indep e

lemma bite_face (i) : (d.face e).thick (diffWall e i) = d.bite := ite_eq_left (Set.mem_range_self _)

lemma mem_face (w) : w ∈ (d.face e).support ↔ ∃ i, diffWall e i = w :=
  Set.Finite.mem_toFinset _

lemma card_face : (d.face e).support.card = Nat.card α := by
  rw [← Set.ncard_coe_finset]
  have h : ((d.face e).support : Set (Wall (α ⊕ β))) = Set.range (diffWall e) :=
    Set.ext (d.mem_face e)
  rw [h, Set.ncard_range_of_injective (diffWall_injective e)]

def wire : Matrix β α ℚ := of fun k i => unit k (e i)

omit [Finite α] [Finite β] in
set_option backward.isDefEq.respectTransparency false in
private lemma fold_eq [DecidableEq β] : fold e = fromCols (wire e) 1 := by
  ext k t
  cases t <;> simp [fold, wire, one_apply, unit]

lemma tangent : (d.face e).IsTangent (fold e) := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [Face.isTangent_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [fold_eq]
    exact Face.row_indep_of_section (S := fromRows 0 1) (by simp [fromCols_mul_fromRows])
  · intro w hw
    obtain ⟨i,rfl⟩ := (d.mem_face e w).mp hw
    have h : fold e *ᵥ (diffCol e i).vec ℚ = 0 := by
      simp [diffCol, Col.vec_diff, Col.vec_axis, mulVec_sub]
      ext
      simp [fold]
    unfold diffWall
    rcases Wall.col_parallel (diffCol e i) 0 with eq|eq <;> simp [eq, h, mulVec_neg]
  · simp [Face.dim, d.card_face]

lemma gramDet_fold : Face.gramDet (fold e) = 2 ^ Nat.card α := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  have hw : (wire e)ᵀ * wire e = 1 := by
    ext
    simp [mul_apply, wire, unit, one_apply]
    simp [eq_comm]
  rw [Face.gramDet_eq, fold_eq, transpose_fromCols, fromCols_mul_fromRows,
    transpose_one, mul_one, add_comm, det_one_add_mul_comm, hw,
    ← two_smul ℚ (1 : Matrix α α ℚ), det_smul, det_one, mul_one, Nat.card_eq_fintype_card]

lemma gramDet_normals :
    Face.gramDet ((d.face e).normals ℚ) = 2 ^ Nat.card α := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  let N := (d.face e).normals ℚ
  have h : N * Nᵀ = (2:ℚ) • 1 := by
    ext ⟨w,hw⟩ ⟨v,hv⟩
    obtain ⟨i,rfl⟩ := (d.mem_face e w).mp hw
    obtain ⟨j,rfl⟩ := (d.mem_face e v).mp hv
    change (diffWall e i).col.vec ℚ ⬝ᵥ (diffWall e j).col.vec ℚ = _
    simp [diffWall_dot, one_apply, (diffWall_injective e).eq_iff]
  rw [Face.gramDet_eq, h, det_smul, det_one, mul_one, Fintype.card_coe, d.card_face]

lemma gram_ratio : (d.face e).b / Face.gramDet (fold e) = d.bite ^ Nat.card α := by
  rw [Face.b, gramDet_normals, gramDet_fold, mul_div_cancel_right₀ _ (by positivity)]
  unfold Face.prodThick
  rw [← d.card_face e, ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro w hw
  obtain ⟨i,rfl⟩ := (d.mem_face e w).mp hw
  exact d.bite_face e i

lemma free (b) (H : Cone α) :
    ∀ w ∈ (d.advance e b H).val.support, (d.face e).Free w := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  intro w hw
  apply ((d.tangent e).mulVec_ne_zero w.col).mp
  intro h
  apply d.fold_support e b H w hw
  rw [← Wall.sq_col, Col.sq_eq, Herm.push_outer, h, Herm.outer_zero]

section Young

variable {ι : Type}

private theorem young (x y : ι → ℚ) :
    d.bite • Herm.outer (x - y) ≤
      (d.eps ^ 2 - d.eps ^ 4) • Herm.outer x + (d.eps - d.eps ^ 3) • Herm.outer y := by
  rw [← sub_nonneg]
  refine (smul_nonneg (mul_nonneg d.pos.le (sub_nonneg.mpr d.small.le))
    (Herm.outer_nonneg (d.eps • x + y))).trans_eq ?_
  ext
  simp [vecMulVec_apply, bite]
  ring

private lemma sum_axis {κ : Type} [Fintype κ] (f : κ ↪ ι) :
    (∑ i, (Col.axis (f i)).sq ℚ) = (1 : Herm κ ℚ).pad f := by
  classical
  simp_rw [← Col.pad_axis, Col.sq_pad]
  rw [← Herm.pad_sum]
  congr 1
  simpa [Col.sq_eq, Col.vec_axis, Herm.diag_one] using
    (Herm.diag_eq_sum (1 : κ → ℚ)).symm

lemma cost_bound :
    (d.face e).cost ≤
      Herm.block ((d.eps ^ 2 - d.eps ^ 4) • 1) ((d.eps - d.eps ^ 3) • (1 : Herm α ℚ).pad e) := by
  classical
  let := Fintype.ofFinite α
  have supp : (d.face e).support = Finset.univ.image (diffWall e) := by ext; simp [d.mem_face]
  rw [Face.cost, supp, Finset.sum_image (diffWall_injective e).injOn,
    Herm.block_eq_pad_add_pad, Herm.pad_smul, Herm.pad_smul, Herm.pad_pad,
    ← sum_axis, ← sum_axis, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [bite_face, diffWall, Wall.sq_wall, diffCol, Col.sq_eq, Col.sq_eq, Col.sq_eq,
    Col.vec_diff (by simp)]
  exact young ..
end Young

def narrow (d : Scale) (α : Type) : Herm α ℚ := d.eps ^ 2 • 1

def σ (d : Scale) (α : Type) : ℚ := (d.eps ^ 2) ^ Nat.card α

lemma σ_pos (α : Type) : 0 < d.σ α := pow_pos (pow_pos d.pos _) _

lemma narrow_delta : (d.narrow α).delta = d.σ α := by
  rw [narrow, Herm.delta_smul (sq_nonneg _), Herm.delta_one, mul_one]
  rfl

omit [Finite α] in
lemma narrow_pd : (d.narrow α).PD := Herm.pd_one.smul (pow_pos d.pos 2)

lemma minus_pd {A : Herm β ℚ}
    (h : (A - (d.eps - d.eps ^ 3) • (1 : Herm α ℚ).pad e).PD) :
    ((d.narrow α).block A - (d.face e).cost).PD := by
  apply Herm.PD.mono _ (sub_le_sub_left (d.cost_bound e) _)
  rw [Herm.block_sub_block, narrow, ← sub_smul, sub_sub_cancel]
  exact (Herm.pd_one.smul (pow_pos d.pos _)).block h

def echo : Herm β ℚ := (1 : Herm α ℚ).push (wire e)

lemma fold_narrow (A : Herm β ℚ) :
    ((d.narrow α).block A).push (fold e) = d.eps ^ 2 • echo e + A := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [narrow, echo, ← Herm.push_smul, fold_eq]
  apply Herm.mat_injective
  simp [Herm.mat_push, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows]

end Scale
end OAI.NumberTheory.BSD.C06.Diagonal
