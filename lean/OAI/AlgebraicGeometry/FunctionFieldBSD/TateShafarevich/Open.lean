module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Ends
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Transfer
public import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.Rational

/-! Assembly of `ShaOpen`. -/

public section
noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

instance [Resolution.Available] [Spread.BasicFacts.{0}] [EtCoherence]
    [SiteTower.Continuity.{1,1,0,0,0}] [SiteTower.Continuity.{1,1,0,1,1}]
    [EtLocalBC.{0}] [EtLocalBC.{1}] [EtIntegralBC.{0}] [EtIntegralBC.{1}]
    [RationalEt.{0}] : ShaOpen where
  torsion B A := fun x => AddSubmonoid.isOfFinAddOrder_coe.mp
    (RationalEt.field (A.et (𝟙 _)) (show 0 < (1:ℤ) by decide) x)
  ends w _ G := w.sha_equiv_endKer G
  transfer := sha_equiv_weil

end OAI.AlgebraicGeometry.FunctionFieldBSD
