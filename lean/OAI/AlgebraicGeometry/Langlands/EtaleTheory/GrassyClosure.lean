module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Grassy
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Grass.GrassProof
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.ConcreteClosure

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

public theorem grassyAPI : GrassyAPI := by
  exact @Grass.proof concrete

end OAI.AlgebraicGeometry.Langlands.EtaleTheory

