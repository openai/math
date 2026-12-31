module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Coda.Curtain
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAPI
public import OAI.NumberTheory.Langlands.ED.Closure
import OAI.NumberTheory.Langlands.FundamentalCurve.Coda.Closure
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.Base.BaseInputs
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas

/-! # Fixed renewal in the tower setting -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Coda

open ArithmeticIntersections Arith ED
open scoped ED.Standard

/-- In a valid base, fixed renewal on some all-prime atlas at every Lie level. -/
public theorem tower_renewal
    {B : Base} [B.Valid] (T : Tower B) [T.Valid] :
    ∃ _ : B.R.NeutralTensor,
      Playbill B.R ∧ ∃ A : T.Atlas, A.Valid ∧ A.Unit ∧
        ∀ q : LieQuotient T.K,
          Curtain (G := q.G) (A.proj (.lie q)) (T.motion q) B.scalar := by
  obtain ⟨_,ec⟩ := B.exists_ec
  obtain ⟨hs,n,_⟩ := B.heightInputs
  have play := fixedRenewal ec
  let := HaveAtlas.proved
  obtain ⟨A,v,u⟩ := HaveAtlas.valid T
  exact ⟨n,play,A,v,u,fun q => play.curtain (G := q.G) ⟨A.phase q,A.full,A.mult⟩ hs⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Coda
