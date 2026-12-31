module

public import OAI.NumberTheory.Langlands.BlochKato.Flow
public import OAI.NumberTheory.Langlands.BlochKato.Kit.Invoice

/-!
# Price flow API
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato


namespace Kit

open Section

class FlowAPI : Prop where
  flow {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [T2Space G]
    {B : Surface G} {F : Fam B.D} [Scene F] [Gates F] {K : Kit F} (h : K.Valid) :
    K.engine.Flow ∧ ∀ d : PosReal, (K.engine.repl d).Flow

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [T2Space G]
    {B : Surface G} {F : Fam B.D} [Scene F] [Gates F] {K : Kit F} [FlowAPI]

lemma Valid.stageFlow (h : K.Valid) : K.engine.Flow :=
  (FlowAPI.flow h).1

lemma Valid.repFlow (h : K.Valid) (d) : (K.engine.repl d).Flow :=
  (FlowAPI.flow h).2 d

end Kit
end OAI.NumberTheory.Langlands.BlochKato
