module

public import OAI.NumberTheory.BSD.C11.H.W.Print
public import OAI.NumberTheory.BSD.C11.C.Lift.DiagLabel
public import OAI.NumberTheory.BSD.Prob.Label.UltraDefs
public import OAI.NumberTheory.BSD.C08.Slot.LabelDefs
public import OAI.NumberTheory.BSD.C08.Slot.JointDefs
public import OAI.NumberTheory.BSD.C11.C.Lift.RawTagLaw
import OAI.NumberTheory.BSD.Cat.Ultra.Limit

/-!
# Tags on Print

Passing grade data through the limit. The definition uses the universal
weak-limit choice on labels. The word tag is always the joint label of
the tags on individual slots.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11.RawW

open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj MeasureTheory

variable {C : ℕ → Stage} [∀ n, (C n).Tensor] [∀ n, (C n).Full]
variable {B : Stage} [B.Tensor] [B.Full]

/-- Tag label at a finite stage. -/
def label (R : RawW C) (n : ℕ) : Label (R.P n).Y.Cut Tag :=
  (R.P n).mural.diag.label (R.tag n)

namespace Print
variable {R : RawW C} {tr : Transport C B} [tr.Exact] (p : R.Print tr)

/-- Tag label in the limit. -/
def tag : Label p.Y.Cut Tag :=
  .ultra p.link.cut R.label

/-- Tag label on a word in the limit. -/
def tagWord (J : Type) [Finite J] :
    Label (tensor (fun _ : J => p.Y)).Cut (J → Tag) :=
  Label.joint (fun j => (Slot.single _ j).label p.tag)

end Print

/-! ## Color moments for interpolation -/

open HeckeWeil.AR Filter Topology

variable (R : RawW C)

lemma sum_color (n : ℕ) (f : R.ℓ → ℝ) :
    ∑ l, len (R.color n l).range * f l =
      ∑ i, (R.P n).p i * f ((R.P n).color i) := by
  have e : (R.diag_color n).label f =
      (R.P n).mural.diag.label (f ∘ (R.P n).color) :=
    (R.P n).mural.diag.label_coarsen _ _
  have h := congrArg (fun x => ∫ t, id t ∂x.mass) e
  simpa only [Diag.label, Label.blocks_integral, Diag.blocks_block, id_eq, Function.comp_apply,
    Mural.range_pin, Mural.len_piece, smul_eq_mul, Pick.p] using h

lemma det_TR (l : R.ℓ) : (R.TR l).det = ((R.T l).det : ℝ) := by
  simp [Herm.det_eq,Matrix.det_fin_two]

namespace Print

variable {R} {tr : Transport C B} [tr.Exact] (p : R.Print tr) (hu : tr.Ultra wFilter)
include hu

lemma tendsto_sum_color (f : R.ℓ → ℝ) :
    Tendsto (fun n => ∑ i, (R.P n).p i * f ((R.P n).color i)) wFilter
      (𝓝 (∑ l, len (p.color l).range * f l)) := by
  simp_rw [← sum_color]
  refine tendsto_finsetSum _ fun l _ => Tendsto.mul_const _ ?_
  simpa using hu.toLimit.tendsto_len (p.rel_color l).range

variable {a : ℝ} (h : RawTagLaw wFilter a (fun n => (R.P n).p) R.tag)
include h

lemma sum_color_T (i j : Fin 2) :
    ∑ l, len (p.color l).range * (R.T l i j : ℝ) = 0 := by
  refine tendsto_nhds_unique (p.tendsto_sum_color hu (fun l => (R.T l i j : ℝ))) ?_
  simpa only [tag_T, TR_apply] using h.mean_T i j

lemma sum_color_det :
    ∑ l, len (p.color l).range * ((R.T l).det : ℝ) = 0 := by
  refine tendsto_nhds_unique (p.tendsto_sum_color hu (fun l => ((R.T l).det : ℝ))) ?_
  simpa only [tag_T, det_TR] using h.mean_det

end Print
end OAI.NumberTheory.BSD.C11.RawW
