module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Mat.Blocks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame
public import Mathlib.Algebra.CharZero.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Frames on families of registers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open CategoryTheory
open scoped Classical

namespace Reg

variable {I : Type} {m : Menu I} {R : Type} [CommRing R]
  {X Y Z W : Reg m R}

/-- The canonical sum frame. -/
def frame (e : X.grade = Y.grade) : SumFrame X Y (X.add Y e) :=
  have h₁ : Allowed (X := X) (Y := X.add Y e) (Mat.inl X.shape Y.shape R) :=
    Allowed.graph (X := X) (Y := X.add Y e) (f := fun _ => Sum.inl) rfl fun _ => Sum.inl_injective
  have h₂ : Allowed (X := Y) (Y := X.add Y e) (Mat.inr X.shape Y.shape R) :=
    Allowed.graph (X := Y) (Y := X.add Y e) (f := fun _ => Sum.inr) e.symm fun _ => Sum.inr_injective
  {
  inl := ⟨_, h₁⟩
  inr := ⟨_, h₂⟩
  fst := ⟨_, h₁.tr⟩
  snd := ⟨_, h₂.tr⟩
  inl_fst := ext Mat.fst_inl
  inr_fst := ext Mat.fst_inr
  inl_snd := ext Mat.snd_inl
  inr_snd := ext Mat.snd_inr
  total := ext Mat.sum_proj }


theorem mat_frame_inl (e : X.grade = Y.grade) : mat (frame e).inl = Mat.inl X.shape Y.shape R := rfl
theorem mat_frame_inr (e : X.grade = Y.grade) : mat (frame e).inr = Mat.inr X.shape Y.shape R := rfl
theorem mat_frame_fst (e : X.grade = Y.grade) : mat (frame e).fst = Mat.fst X.shape Y.shape R := rfl
theorem mat_frame_snd (e : X.grade = Y.grade) : mat (frame e).snd = Mat.snd X.shape Y.shape R := rfl

@[simp] theorem tr_frame_inl (e : X.grade = Y.grade) : tr (frame e).inl = (frame e).fst := rfl
@[simp] theorem tr_frame_inr (e : X.grade = Y.grade) : tr (frame e).inr = (frame e).snd := rfl
@[simp] theorem tr_frame_fst (e : X.grade = Y.grade) : tr (frame e).fst = (frame e).inl := rfl
@[simp] theorem tr_frame_snd (e : X.grade = Y.grade) : tr (frame e).snd = (frame e).inr := rfl

theorem iso_of (g : X.grade = Y.grade) (h : X.cnt = Y.cnt) : Nonempty (X ≅ Y) := by
  obtain ⟨e⟩ := Reindex.of_card_eq (A := X.shape) (B := Y.shape)
    fun i => by rw [card, card, g, h]
  exact ⟨perm ⟨g,e⟩⟩

section
variable [Nonempty I] [CharZero R]

theorem nonzero (X : Reg m R) : 𝟙 X ≠ 0 := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨a⟩ : Nonempty (X.shape i) := inferInstance
  have := congrArg (fun f => mat f i a a) h
  simp at this


theorem same {f : X ⟶ Y} {g : Y ⟶ X} (e : f ≫ g = 𝟙 X) : X.grade = Y.grade := by
  by_contra h
  rw [cross h f, Limits.zero_comp] at e
  exact X.nonzero e.symm

theorem of_iso (e : X ≅ Y) : X.grade = Y.grade ∧ X.cnt = Y.cnt := by
  have g := same e.hom_inv_id
  refine ⟨g, ?_⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  have h := congrArg (fun f => Matrix.trace (mat f i)) e.hom_inv_id
  have k := congrArg (fun f => Matrix.trace (mat f i)) e.inv_hom_id
  simp only [mat_comp, Mat.mm_apply, mat_id, Mat.one_apply, Matrix.trace_one] at h k
  rw [Matrix.trace_mul_comm, k] at h
  have q : X.shape.card i = Y.shape.card i := Nat.cast_injective h.symm
  rw [card,card, g] at q
  exact Nat.eq_of_mul_eq_mul_left (Y.grade_pos i) q


theorem frame_spec (s : SumFrame X Y Z) :
    X.grade = Z.grade ∧ Y.grade = Z.grade ∧ X.cnt + Y.cnt = Z.cnt := by
  have h := same s.inl_fst
  have g := same s.inr_snd
  exact ⟨h,g,(of_iso ((frame (h.trans g.symm)).bin.iso s.bin)).2⟩

end



section
variable (s : SumFrame X Y Z)

/-- Chart from canonical sum to arbitrary frame. -/
def joinMat : Mat Z.shape (X.shape + Y.shape) R := Mat.cols (mat s.inl) (mat s.inr)

/-- Its inverse. -/
def splitMat : Mat (X.shape + Y.shape) Z.shape R := Mat.rows (mat s.fst) (mat s.snd)

@[simp] theorem join_split : joinMat s ◆ splitMat s = 1 := by
  unfold joinMat splitMat
  rw [Mat.cols_rows]
  exact congrArg mat s.total

@[simp] theorem split_join : splitMat s ◆ joinMat s = 1 := by
  apply Mat.ext_rows <;> apply Mat.ext_cols <;>
    simp [joinMat, splitMat, ← mat_comp]

@[simp] theorem join_split_assoc {A} (x : Mat Z.shape A R) :
    joinMat s ◆ splitMat s ◆ x = x := by rw [← Mat.mm_assoc]; simp

@[simp] theorem split_join_assoc {A} (x : Mat (X.shape + Y.shape) A R) :
    splitMat s ◆ joinMat s ◆ x = x := by rw [← Mat.mm_assoc]; simp

theorem join_frame (e : X.grade = Y.grade) : joinMat (frame e) = 1 :=
  Mat.cols_inl_inr

theorem split_frame (e : X.grade = Y.grade) : splitMat (frame e) = 1 :=
  Mat.rows_fst_snd


theorem mat_lift (f : W ⟶ X) (g : W ⟶ Y) :
    mat (s.bin.lift f g) = joinMat s ◆ Mat.rows (mat f) (mat g) := by
  rw [joinMat, Mat.cols_rows]
  rfl

theorem mat_desc (f : X ⟶ W) (g : Y ⟶ W) :
    mat (s.bin.desc f g) = Mat.cols (mat f) (mat g) ◆ splitMat s := by
  rw [splitMat, Mat.cols_rows]
  rfl

variable {A B} (t : SumFrame A B W)

theorem mat_mat (a : X ⟶ A) (b : Y ⟶ A) (c : X ⟶ B) (d : Y ⟶ B) :
    mat (s.bin.mat t.bin a b c d) =
      joinMat t ◆ Mat.block (mat a) (mat b) (mat c) (mat d) ◆ splitMat s := by
  simp only [BinSum.mat, mat_desc, mat_lift]

  rw [Mat.block, Mat.rows_mm]

theorem mat_map (a : X ⟶ A) (b : Y ⟶ B) :
    mat (s.bin.map t.bin a b) =
      joinMat t ◆ Mat.bidi (mat a) (mat b) ◆ splitMat s :=
  mat_mat ..

theorem mat_iso (u : SumFrame X Y W) :
    mat (s.bin.iso u.bin).hom = joinMat u ◆ splitMat s := by
  simp [mat_map]

end

end Reg
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
