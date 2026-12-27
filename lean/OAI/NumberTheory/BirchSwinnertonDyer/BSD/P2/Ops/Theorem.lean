module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.OpsAssembly
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Package
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Geo

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Concert


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops

universe v w

public theorem assemble {K : Type} [Fintype K] {pens : K → Pencil}
    (hg : ∀ k, (pens k).IsGeom)
    {u : Factorial} (t : TilePackage.{0} u pens) :
    Assembly.{v,w} pens (t.T.wire 1).square.pairTable := by
  exact concert_assembly hg t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops
