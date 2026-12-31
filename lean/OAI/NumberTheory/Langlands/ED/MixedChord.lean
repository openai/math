module

public import OAI.NumberTheory.Langlands.ED.Chord
public import OAI.NumberTheory.Langlands.ED.Scalar.VHTangent
public import OAI.NumberTheory.Langlands.ED.Width.WidthBlock
public import OAI.NumberTheory.Langlands.ED.Stretch
import OAI.NumberTheory.Langlands.ED.Width.WidthBlockBasic

/-! # Mixed widths and the quadratic path formula -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open Scalar

variable {d e : Type} {ι : Type*}

namespace Width

theorem offBlock_mat (x : d → GaussRat) (y : e → GaussRat) :
    (offBlock x y).mat = chord (leftRow (asC x)) (rightRow (asC y)) := by
  ext i j
  cases i <;> cases j <;>
    simp [chord, dir_apply, mat, complex, offBlock, asC]

variable [Fintype ι] (x : ι → d → GaussRat) (y : ι → e → GaussRat)

def rack : Width (d ⊕ e) :=
  ∑ i, offBlock (x i) (y i)

theorem corner_inl_rack : (rack x y).corner Sum.inl = 0 := by
  simp [rack]

theorem corner_inr_rack : (rack x y).corner Sum.inr = 0 := by
  simp [rack]

theorem rack_mat :
    (rack x y).mat = ∑ i, chord (leftRow (asC (x i))) (rightRow (asC (y i))) := by
  classical
  unfold rack
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.sum_insert h, Finset.sum_insert h, mat_add, ih, offBlock_mat]

theorem stretch_rack (z : ℂ) :
    stretch tag z (rack x y).mat = z • (rack x y).mat := by
  rw [rack_mat, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ext j k
  cases j <;> cases k <;>
    simp [stretch_apply, tag, chord, dir_apply]
  ring

end Width

open ArithmeticIntersections
open Width

variable [Fintype ι] [Fintype d] [Fintype e] [Division] [PencilExtension.{0}]
variable {R : Arith} {s : Scalar R}
variable {X : Diagram (d ⊕ e) R.B} {D : Set (Width (d ⊕ e))}

theorem Scalar.Family.bdeg_rack
    (ha : s.Family D X) (zero : 0 ∈ D)
    (quad : Quadratic tag (euler bdeg D X))
    (x : ι → d → GaussRat) (y : ι → e → GaussRat)
    (mem : rack x y ∈ D) :
    bdeg (X (rack x y)) = bdeg (X 0) +
      2 * ∑ i, bend D X (leftRow (x i)) (rightRow (y i)) +
      ∑ i, ∑ j, chordTerm (euler bdeg D X)
        (leftRow (asC (x i))) (rightRow (asC (y i)))
        (leftRow (asC (x j))) (rightRow (asC (y j))) := by
  have h := quad (rack x y).mat
  simp only [stretch_rack] at h
  have f := ha.isDegree.toRect.eval_chord (ha.isDegree.real ha.upper)
    (fun i => leftRow (asC (x i))) (fun i => rightRow (asC (y i))) (rack_mat ..) h
  rw [ha.isDegree.eval mem, ha.bdeg_zero_eval zero, Complex.ofReal_re, Complex.ofReal_re] at f
  simpa only [bend, asC_left, asC_right] using f

end OAI.NumberTheory.Langlands.ED
