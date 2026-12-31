module

public import OAI.NumberTheory.Langlands.ED.Curve
public import OAI.NumberTheory.Langlands.AG.QC.Line.Basic
public import OAI.NumberTheory.Langlands.AG.QC.Tensor
public import OAI.NumberTheory.Langlands.AG.QC.Unit

/-! # The line of the origin -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG

/-- Data of the origin line with basic pencil in its square. -/
class OriginData [Curve] where
  /-- The line of the divisor [0]. -/
  theta : QC.Line E
  /-- Rigidification at the origin. -/
  thetaFrame : theta.Frame (0 : E (CommAlgCat.of K0 K0))
  /-- The tautological section (vanishing at zero). -/
  thetaSec : QC.unit E ⟶ theta.sheaf
  /-- The square of the tautological section. -/
  thetaS : QC.unit E ⟶ theta.sheaf.tensor theta.sheaf
  /-- The second section of the basic pencil, given by the x-coordinate. -/
  thetaT : QC.unit E ⟶ theta.sheaf.tensor theta.sheaf

export OriginData (theta thetaFrame thetaSec thetaS thetaT)

end OAI.NumberTheory.Langlands.ED
