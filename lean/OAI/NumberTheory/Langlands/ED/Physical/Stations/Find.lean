module

public import OAI.NumberTheory.Langlands.ED.Physical.Available
public import OAI.NumberTheory.Langlands.Relay
import OAI.NumberTheory.Langlands.Base.BaseScalar

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

variable [Division]

theorem Stations.found (h : Stations) (B : Base) [B.Valid] : Found B :=
  ⟨B.heightScalar_valid,h B⟩

theorem Stations.available [Arith.SeparationTransport] [OC.BaseAPI] [OC.Transport]
    [Arith.ExistsECAPI] (h : Stations) : Available := by
  intro A _ _ ha D hs
  constructor
  · obtain ⟨B,g,m⟩ := A.exists_ec_of ha hs
    have := g.valid
    exact ⟨B,this,h.found B,m⟩
  · intro _ ec
    have := (Base.good (OC.BaseAPI.regular ha) ec hs ha).valid
    exact h.found A

end OAI.NumberTheory.Langlands.ED.Physical
