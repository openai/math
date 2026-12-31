module

public import OAI.NumberTheory.Langlands.Row.FBLMSCellOps
public import OAI.NumberTheory.Langlands.BF.LocalBring

/-!
# Floored images read on completed forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BF

open CategoryTheory.Langlands

universe u
variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{u}]
variable {A B : Row (FB C)}

/-- Even using the generic image of the bounded arrow gives the same act on d₂ points.
Adds to the dictionary of `Row.FBLMSCellOps`, using its density argument. -/
theorem val_asCell_bring (f : Wire A B) (x : FB.system C A) (y : FB.system C B) :
    (B.asCell (bring f x y)).val =
      CForm.push (bmapGen f) (A.asCell x).val (B.asCell y).val := by
  let a := fun p : FB.system C A × FB.system C B => (B.asCell (bring f p.1 p.2)).val
  let b := fun p : FB.system C A × FB.system C B =>
    CForm.push (bmapGen f) (A.asCell p.1).val (B.asCell p.2).val
  change a (x,y) = b (x,y)
  refine (A.dense_point.prodMap B.dense_point).induction_on (x,y) (isClosed_eq ?_ ?_) ?_
  · exact EBT.Cell.continuous_val.comp (B.asCell.continuous.comp
      (continuous_bring f continuous_fst continuous_snd))
  · exact CForm.continuous_push _
      (EBT.Cell.continuous_val.comp (A.asCell.continuous.comp continuous_fst))
      (EBT.Cell.continuous_val.comp (B.asCell.continuous.comp continuous_snd))
  · rintro ⟨u,v⟩
    dsimp only [a, b, Prod.map]
    rw [bring_point, B.val_asCell_point, BL.toForm_push,
      A.val_asCell_point, B.val_asCell_point, CForm.push_mk]

open scoped Ac

/-- E.g. a fixed generic arrow with an amended strike, referenced
at a pair of points with a lower (respectively upper) scalar bound.
Intended for the extra reading of :tensor or :jointloss without
postcomposition when the bounded comparison lattice G is given
on its own bundle. Use at just one comparison point, taking
the shifts as low/high as needed. -/
theorem exists_wire {s t : ℝ} {f : Mor (gen C A.obj) (gen C B.obj)}
    (h : CForm.Integral (A.asCell (shift 0 s)).val (B.asCell (shift 0 t)).val f) :
    ∃ g : Wire A B, bmapGen g = f := by
  rw [← A.point_base, ← A.point_shift, A.val_asCell_point,
      ← B.point_base, ← B.point_shift, B.val_asCell_point, CForm.integral_mk] at h
  exact BL.exists_bmapGen h

end OAI.NumberTheory.Langlands.BF
