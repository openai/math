module

public import OAI.MathematicalPhysics.NewtonianGravity.Center
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Density

/-!
# Volume on center variables

Use ordinary product volume on the defining pairs (or pair of vectors).
Like the other typeclass arguments for `Center`, this is intended for d a
variable or a concrete literal (not larger expressions partially reducing
the nat-cases in `Center`).
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity

open Center MeasureTheory Symp

instance Center.instMeasureSpace (d) : MeasureSpace (Center d) := by
  match d with
  | 0 | 1 => exact (inferInstance : MeasureSpace (V 0 × V 0))
  | 2 => exact (inferInstance : MeasureSpace Pair)
  | 3 => exact (inferInstance : MeasureSpace (Pair × Pair))
  | n + 4 => exact (inferInstance : MeasureSpace (V (n + 3) × V (n + 3)))

instance Center.instBorel (d) : BorelSpace (Center d) := by
  match d with
  | 0 | 1 => exact (inferInstance : BorelSpace (V 0 × V 0))
  | 2 => exact (inferInstance : BorelSpace Pair)
  | 3 => exact (inferInstance : BorelSpace (Pair × Pair))
  | n + 4 => exact (inferInstance : BorelSpace (V (n + 3) × V (n + 3)))

set_option synthInstance.maxSize 512 in
instance Center.instHaar (d) : Measure.IsAddHaarMeasure (volume : Measure (Center d)) := by
  match d with
  | 0 | 1 => exact (inferInstance : Measure.IsAddHaarMeasure (volume : Measure (V 0 × V 0)))
  | 2 => exact (inferInstance : Measure.IsAddHaarMeasure (volume : Measure Pair))
  | 3 => exact (inferInstance : Measure.IsAddHaarMeasure (volume : Measure (Pair × Pair)))
  | n + 4 =>
    exact (inferInstance : Measure.IsAddHaarMeasure (volume : Measure (V (n + 3) × V (n + 3))))

@[simp] lemma density_centerForm (d) : density (centerForm d) = 1 := by
  match d with
  | 0 | 1 => exact density_canon (V 0)
  | 2 => exact density_canon ℝ
  | 3 => rw [centerForm_three, density_prodForm, density_canon, one_mul]
  | n + 4 => exact density_canon (V (n + 3))

lemma Center.jac_toQP (d) : jac (toQP d).toContinuousLinearMap = 1 := by
  have h := (preserves_toQP d).density_eq (toQP d).toLinearEquiv.finrank_eq
  rw [density_centerForm, density_canon, one_mul] at h
  exact h.symm

end OAI.MathematicalPhysics.NewtonianGravity
