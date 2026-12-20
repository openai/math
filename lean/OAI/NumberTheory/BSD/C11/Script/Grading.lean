module

public import OAI.NumberTheory.BSD.C11.Script.Book
public import OAI.NumberTheory.BSD.C11.GradeColumn.QDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Quaternion Matrix RealInnerProductSpace
open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.BSD.C11

variable {G : Stage} [G.Tensor] {X Y : G.Obj} {ι κ : Type} {J : Type} [PartialOrder J]

namespace Script

variable [Fintype J] [G.Full] {m : Mural J X Y}

/-- The wordwise grading predicate on two scripts, given the tensor grading
assignment on all words and the letter shift data. The (block) shift
is *subtracted* in assigning degrees after grading. -/
structure Grading (S : Script X ι) (T : Script Y ι) (b : Book m) (q : J → QHerm ι) : Prop where
  col (w : Duo X Y ι) :
    (S.col w.left).Grades (T.col w.right) (b.mur w) (w.shifts q)

namespace Grading

variable {S : Script X ι} {T : Script Y ι} {b : Book m} {q : J → QHerm ι}

theorem col_zero (h : S.Grading T b 0) (w : Duo X Y ι) :
    (S.col w.left).Grades (T.col w.right) (b.mur w) 0 := by
  rw [← Shape.shifts_zero w.toShape]
  exact h.col w

theorem flat (h : S.Grading T b q) (w : Duo X Y ι) :
    (b.mur w).net.QFlat (S.col w.left).base := (h.col w).flat

variable [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem rebase (h : S.Grading T b q) (M : Matrix ι κ ℍ) :
    (S.rebase M).Grading (T.rebase M) b (fun j => (q j).cong Mᴴ) where
  col w := by
    refine ⟨fun A hA => ?_⟩
    rw [rebase_col, rebase_col, QColumn.scalar_rebase, QColumn.scalar_rebase,
      ← b.rebase w ι]
    have he : (fun j => ⟪w.shifts (fun j => (q j).cong Mᴴ) j, A⟫) =
        (fun j => ⟪(w.rebase ι).shifts q j, A.cong (w.up M)⟫) := by
      funext j
      rw [Shape.shifts_cong, QHerm.inner_cong_right]
    rw [he]
    exact (h.col (w.rebase ι)).scalar _ _

theorem rebase_zero (h : S.Grading T b 0) (M : Matrix ι κ ℍ) :
    (S.rebase M).Grading (T.rebase M) b 0 := by
  change (S.rebase M).Grading (T.rebase M) b (fun _ => 0)
  simpa only [Pi.zero_apply, QHerm.cong_zero] using h.rebase M

end Grading
end Script
end OAI.NumberTheory.BSD.C11
