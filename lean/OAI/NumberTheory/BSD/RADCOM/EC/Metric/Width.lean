module
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Canon
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Theta
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Lin

/-!
# Canonical gauge on widths
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open CategoryTheory AG AG.Space

variable (E : Curve) {ι : Type}

theorem poincare_canonical {Y : Space KB} [Y.Group] {x y : Y ⟶ E.X KB}
    (hx : x.Additive) (hy : y.Additive) :
    (E.poincare x y).Canonical :=
  (E.theta_canonical.pull (hx.add hy)).sub
    ((E.theta_canonical.pull hx).add (E.theta_canonical.pull hy))

variable (I : OptI KB) (c : ι → Color)

theorem axisLine_canonical (i : ι) : (E.axisLine KB c i).Canonical :=
  ((c i).curve E).theta_canonical.pull (E.axis_additive KB c i)

theorem width_canonical (W : HMat ι) : (E.width I c W).Canonical := by
  rw [width_def]
  refine .finsum fun i => .finsum fun j => ?_
  rw [widthTerm]
  split
  · exact (E.axisLine_canonical c i).zsmul _
  unfold cross
  have hi := E.axis_additive KB c i
  have hj := (E.axis_additive KB c j).comp (E.colorId_additive KB (c i) (c j))
  exact .add (.zsmul (((c i).curve E).poincare_canonical hi hj) _)
    (.zsmul (((c i).curve E).poincare_canonical hi (hj.comp (E.colorI_additive I _))) _)

end OAI.NumberTheory.BSD.RADCOM.Curve
