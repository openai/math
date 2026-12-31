module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.AdicProper
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper.LynFormula
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Universal
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.LynBeam
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.BAPI
public import OAI.NumberTheory.Langlands.AG.AffineLimitAPI

/-! Inputs used to obtain UpperWeights. -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
open NumberTheory.Langlands.AG

public class Inputs : Prop extends LynFormula, LynFacts, LynBeam, Concrete, ProperBC,
    ProperAdic, UniversalCycle, AffineLimitLaw

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Upper
