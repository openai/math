module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Charge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Isogeny
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.ArchDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.BlochSemi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.StandardTori
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.ChargeAccess
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Stamps


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
open Common

theorem lambda_eq_of_geom (B : Basin) {Y Z : GS ℚ} [Y.IsSplitSemiAV] [Z.IsSplitSemiAV]
    (h : Y.GeomIsogenous Z) : B.lambda Y = B.lambda Z :=
  by
    simp only [lambda_eq]
    exact B.pool.charge_geom h

theorem lambda_prod (B : Basin) (A A' : AV ℚ) :
    B.lambda (A.prod A').toGS = B.lambda A.toGS + B.lambda A'.toGS :=
  by
    simp only [lambda_eq,Pool.charge_eq_reduce,← map_add]
    exact congrArg Lambda.reduce (B.pool.stamp_prod A.toGS A'.toGS)

theorem lambda_pi (B : Basin) {ι : Type} [Fintype ι] (A : ι → AV ℚ) :
    B.lambda (AV.pi A).toGS = ∑ i, B.lambda (A i).toGS :=
  by
    simp only [lambda_eq,Pool.charge_eq_reduce,← map_sum]
    exact congrArg Lambda.reduce (B.pool.stamp_pi fun i => (A i).toGS)

theorem lambda_bloch (B : Basin) (A : AV ℚ) [A.BlochSetup] :
    B.lambda A.G = B.lambda A.toGS + A.rank • B.lambda (GS.Gm ℚ) :=
  by
    simp only [lambda_eq,Pool.charge_eq_reduce]
    rw [Pool.stamp_bloch,map_add,map_nsmul]

theorem lambda_decomp (B : Basin) (Y : GS ℚ) [Y.IsSplitSemiAV] :
    ∃ (A : AV ℚ) (r : ℕ), B.lambda Y = B.lambda A.toGS + r • B.lambda (GS.Gm ℚ) :=
  by
    obtain ⟨A,r,h⟩ := B.pool.stamp_decomp Y
    refine ⟨A,r,?_⟩
    simp only [lambda_eq,Pool.charge_eq_reduce,h,map_add,map_nsmul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
