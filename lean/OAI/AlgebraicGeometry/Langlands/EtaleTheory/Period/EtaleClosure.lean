module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.EtaleAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Comparison
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.DAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicProper
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Chern
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Inf.EtaleAPI
public import OAI.NumberTheory.Langlands.AG.ChowLemma
public import OAI.NumberTheory.Langlands.BdRPlus.Ainf

import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Ready
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Studio.Calibrate
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Exhibit
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period.Areal

/-! Period comparison for smooth proper schemes.
The upstream hypotheses are separate blocks. -/

public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period

open NumberTheory.Langlands

open ArithmeticGeometry.Langlands.FF

theorem cmpAPI
    [AG.ChowLemma] [Concrete] [ProperBC] [ProperAdic] [DR.API] [RAdic.WheelLaws]
    [HTheory.ComparisonAPI]
    (rz : Inf.RZAPI) (affine : Inf.AffineAPI)
    (crystal : ∀ p [Fact (Nat.Prime p)], Inf.CrystalLocal p)
    (generic : ∀ p [Fact (Nat.Prime p)], Inf.GenericIso p)
    (cmp : ∀ p [Fact (Nat.Prime p)], Nonempty (Inf.Comparison p))
    [PeriodRings] [PeriodRingModel] [Theory] [Theta] [PeriodRealization] [WittData] [Divisors] :
    CmpAPI := by
  constructor
  intro p hp
  obtain ⟨r⟩ := realizer p
  obtain ⟨c⟩ := cmp p
  let s : Studio p := ⟨r,c,affine,crystal p,prepared (generic p)⟩
  exact s.miniature.bridge (RAdic.WheelLaws.laws _) (s.calibrate rz)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Period
