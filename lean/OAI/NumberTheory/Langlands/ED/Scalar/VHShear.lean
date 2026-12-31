module

public import OAI.NumberTheory.Langlands.ED.Scalar.VHTangent
import OAI.NumberTheory.Langlands.ED.BoxAssoc
import OAI.NumberTheory.Langlands.ED.BoxCompare

/-!
# The vertical-horizontal shear and duplication

The shear is the linear term at the origin in a mixed block
direction (one mixed edge). Associativity and splitting say what
happens to it when we duplicate the vertical family.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Scalar

open ArithmeticIntersections Arith

variable [Division]
variable {R : Arith}
variable {d e : Type} [Fintype d] [Fintype e]
variable {D : Set (Width d)}
variable {s : Scalar R} {A : Diagram d R.B} {B : Diagram e R.B}

def shear (s : Scalar R) (D : Set (Width d)) (A : Diagram d R.B) (B : Diagram e R.B)
    (x : d → GaussRat) (y : e → GaussRat) : ℝ :=
  bend (joint D Set.univ) (s.prod D Set.univ A B) (leftRow x) (rightRow y)

namespace Family

variable [Division.Laws] [PencilExtension.{0}]
variable (ha : s.Family D A) (hb : s.Family Set.univ B)
include ha hb

theorem shear_add (x z : d → GaussRat) (y : e → GaussRat) :
    s.shear D A B (x + z) y = s.shear D A B x y + s.shear D A B z y := by
  have h : leftRow (e := e) (x + z) = leftRow x + leftRow z := by
    ext1 i; cases i <;> simp
  unfold shear
  rw [h, (ha.prod hb).bend_add]

theorem shear_smul (x : d → GaussRat) (y : e → GaussRat) (c : ℚ) :
    s.shear D A B (c • x) y = c * s.shear D A B x y := by
  have h : leftRow (e := e) (c • x) = c • leftRow x := by
    ext1 i; cases i <;> simp
  unfold shear
  rw [h, (ha.prod hb).bend_smul]

theorem shear_self_swap (x : d → GaussRat) (y : e → GaussRat) :
    s.shear (joint D D) (s.prod D D A A) B (leftRow x) y =
      s.shear (joint D D) (s.prod D D A A) B (rightRow x) y := by
  have hd := (ha.prod ha).upper
  have h := ha.isBox ha
  have k := (ha.prod ha).isBox hb
  have swap := h.swap h ha.effective ha.upper ha.upper
  have cmp := swap.box Compares.id k k ha.effective hd.domain hb.upper.domain hd hb.upper
  have hf := (ha.prod ha).prod hb
  unfold shear
  refine hf.bend_compare _ _ hf cmp _ _ ?_ ?_
  · simp only [asC_left, asC_right, rowAct_fromBlocks_left, rowAct_mark_left]
    rw [show Sum.swap ∘ Sum.inl = (@Sum.inr d d) from rfl, rowAct_inr]
  · simp only [asC_right, rowAct_fromBlocks_right, rowAct_id]

theorem shear_self_right (zero : 0 ∈ D) (deg : bdeg (A 0) = 0)
    (x : d → GaussRat) (y : e → GaussRat) :
    s.shear (joint D D) (s.prod D D A A) B (rightRow x) y =
      brank (A 0) * s.shear D A B x y := by
  have right := ha.isBox (ha.prod hb)
  have cmp := ((ha.prod ha).isBox hb).assoc right (ha.isBox ha) (ha.isBox hb) ha.effective
    ha.upper ha.upper hb.upper
  unfold shear
  rw [← ha.bend_split (ha.prod hb) right zero deg]
  refine ((ha.prod ha).prod hb).bend_compare _ _ (ha.prod (ha.prod hb)) cmp _ _ ?_ ?_
  · simp only [asC_left, asC_right, rowAct_mark_left, rowAct_mark_right]
    rw [show (Equiv.sumAssoc d d e ∘ Sum.inl) ∘ Sum.inr = Sum.inr ∘ Sum.inl from rfl,
      ← markMatrix_mul, rowAct_mul, rowAct_inl, rowAct_inr]
  · simp only [asC_right, rowAct_mark_right]
    rw [show Equiv.sumAssoc d d e ∘ Sum.inr = Sum.inr ∘ Sum.inr from rfl,
      ← markMatrix_mul, rowAct_mul, rowAct_inr, rowAct_inr]

end Family
end OAI.NumberTheory.Langlands.ED.Scalar
