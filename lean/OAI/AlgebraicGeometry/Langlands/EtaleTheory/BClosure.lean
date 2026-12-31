module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
public import OAI.NumberTheory.Langlands.AG.SpreadAPI
public import OAI.NumberTheory.Langlands.AG.ChowLemma
public import OAI.NumberTheory.Langlands.AG.LineFacts
public import OAI.NumberTheory.Langlands.AG.NormalAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.PicDescent

import OAI.AlgebraicGeometry.Langlands.EtaleTheory.IntegralProof
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FirstRow
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LaurentGluing
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BProper
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LynProof
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Mu.Vanishing
import OAI.NumberTheory.Langlands.HasRank.Invertible

/-!
# Proper base change closure

Modulo specified other blocks.
-/

public section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open NumberTheory.Langlands.AG

theorem baseChange [Concrete] [AffineSpreadLaw] [ChowLemma]
    [FieldNormalizationAPI ℤ] [LynFacts] [PicDescent] : ProperBC := by
  have : IntegralBC := integralBC
  have : FirstRow := firstRow
  have : LaurentGluing := laurentGluing
  have : RootTest :=
    ⟨fun _ _ _ hn h r f => Mu.vanish_spec h
      (fun x => r.pow hn.out x) (fun _ _ _ a => f _ a.invertible)⟩
  have : LynVan := lynVan
  exact properBC

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
