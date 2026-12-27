module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Edge.Mean
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Edge.Packet.Register

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Edge
open P2 P2.H

/-- Edge collision: under near gate equivariance and the two unit conditions
of `Good`, window means for a short arithmetic progression of endpoints
are almost identical. -/
public theorem collision {k : Knob} {s : Stage k} {A : Arith} [TensorSlope A]
    {V : A.C} [Neutral V] (hm : mass V = 1)
    {ι : Type*} [Fintype ι] {R : Region A ι} (hw : ∑ v, R.weight v = 1)
    {tag : (Fin s.m → ℤ) → ι → SimpleScore (Cut V)}
    {root : ι → SimpleScore (Cut V)} (hg : Good s R tag root) : Hit s R tag := by
  exact hg.hit_of_pair hw hm (hg.packet hw hm).closePair

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Edge
