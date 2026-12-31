module

public import OAI.NumberTheory.Langlands.AG.GD.FiberChar
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A pair of equivariant bundles, filtered in opposite ways
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
  {f : Y ⟶ X} {A B : CommAlgCat.{0} k}
  {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

namespace GD

structure Pane (G : GD X) (p : ι → Prop) where
  src : Coin G ι
  dst : Coin G ι
  src_zero {A : CommAlgCat.{0} k} (g : G.arr A) : ∀ i, p i → ∀ j, ¬ p j → src.mat g i j = 0
  dst_zero {A : CommAlgCat.{0} k} (g : G.arr A) : ∀ i, ¬ p i → ∀ j, p j → dst.mat g i j = 0
  match_diag {A : CommAlgCat.{0} k} (g : G.arr A) {i j : ι} (h : p i ↔ p j) :
    src.mat g i j = dst.mat g i j

namespace Pane

variable {p : ι → Prop} (P : Pane G p)

def pull (u : Map H G f) : Pane H p where
  src := P.src.pull u
  dst := P.dst.pull u
  src_zero _ := P.src_zero _
  dst_zero _ := P.dst_zero _
  match_diag _ _ _ h := P.match_diag _ h

variable [DecidablePred p]

lemma unit_blocks (g : G.arr A) :
    IsUnit ((P.src.mat g).submatrix (Subtype.val (p:=p)) (Subtype.val (p:=p))) ∧
    IsUnit ((P.src.mat g).submatrix
      (Subtype.val (p:=fun i => ¬p i)) (Subtype.val (p:=fun i => ¬p i))) := by
  have h := P.src.unit g
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.twoBlockTriangular_det' _ p (P.src_zero g),
    IsUnit.mul_iff] at h
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
  exact h

def high : Coin G {i // p i} where
  mat g := (P.src.mat g).submatrix Subtype.val Subtype.val
  map _ _ := by rw [← P.src.map]; rfl
  comp g h e := by
    rw [P.src.comp]
    ext i j
    rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply,
      ← Fintype.sum_subtype_add_sum_subtype p]
    refine (congrArg (_ + ·) (Finset.sum_eq_zero ?_)).trans (add_zero _)
    intro k _
    rw [P.src_zero _ _ i.prop _ k.prop, zero_mul]
  unit _ := (P.unit_blocks _).1

def low : Coin G {i // ¬ p i} where
  mat g := (P.src.mat g).submatrix Subtype.val Subtype.val
  map _ _ := by rw [← P.src.map]; rfl
  comp g h e := by
    rw [P.src.comp]
    ext i j
    rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply,
      ← Fintype.sum_subtype_add_sum_subtype p]
    refine (congrArg (· + _) (Finset.sum_eq_zero ?_)).trans (zero_add _)
    intro k _
    rw [P.src_zero _ _ k.prop _ j.prop, mul_zero]
  unit _ := (P.unit_blocks _).2

lemma high_pull (u : Map H G f) : (P.pull u).high = P.high.pull u := rfl
lemma low_pull (u : Map H G f) : (P.pull u).low = P.low.pull u := rfl

lemma high_mat_dst (g : G.arr A) :
    P.high.mat g = (P.dst.mat g).submatrix Subtype.val Subtype.val :=
  Matrix.ext fun i j => P.match_diag g (iff_of_true i.prop j.prop)

lemma low_mat_dst (g : G.arr A) :
    P.low.mat g = (P.dst.mat g).submatrix Subtype.val Subtype.val :=
  Matrix.ext fun i j => P.match_diag g (iff_of_false i.prop j.prop)

lemma cls_src :
    P.src.line.cls = P.high.line.cls + P.low.line.cls :=
  Char.cls_add _ _ _ fun g => Matrix.twoBlockTriangular_det' _ p (P.src_zero g)

lemma cls_dst :
    P.dst.line.cls = P.high.line.cls + P.low.line.cls := by
  refine Char.cls_add P.high.det P.low.det P.dst.det ?_
  intro A g
  change (P.dst.mat g).det = (P.high.mat g).det * (P.low.mat g).det
  rw [high_mat_dst, low_mat_dst]
  exact Matrix.twoBlockTriangular_det _ p (P.dst_zero g)

omit [DecidablePred p] in
lemma cls_dst_eq_src : P.dst.line.cls = P.src.line.cls := by
  classical
  exact P.cls_dst.trans P.cls_src.symm

end Pane
end GD
end OAI.NumberTheory.Langlands.AG
